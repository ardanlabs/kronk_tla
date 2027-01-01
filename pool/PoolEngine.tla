---------------------------- MODULE PoolEngine ----------------------------
(***************************************************************************)
(* A model of sdk/pool/engine: acquisition, shared loads, reservations,    *)
(* eviction and shutdown.  Manual sections 20.5.2 and 20.5.3 state the     *)
(* rules; the invariants at the end of this file are those rules.          *)
(*                                                                         *)
(* Each action is one step that the Go code performs without another       *)
(* goroutine being able to observe a half-way state (one mutex section,    *)
(* one atomic operation, or one call into the cache).  The comment on      *)
(* each action names the Go code it stands for.  When that code changes,   *)
(* change the action with it.                                              *)
(*                                                                         *)
(* Model Kronk handles: Ready and UnloadIfIdle, no direct external Unload.  *)
(* Fold Ready into the lookup: only eviction closes admission here. A     *)
(* racing eviction can win before the lookup or retire the result before  *)
(* admission. Count active use from the admission lock through release,    *)
(* including the permit wait.                                              *)
(* Kronk.Ready also asks Model.Ready, which is false once Model.Unload     *)
(* starts or the inference engine closes its admission. Kronk leaves       *)
(* modelReady before it calls Model.Unload, so the handle state covers the *)
(* first. The second, an engine that ends after a fatal evaluation, is     *)
(* left out here; batchseq/DeadEngine has it.                              *)
(* The shared load retires a closed entry only once its calls have         *)
(* drained, and retries when the callback refuses it as in use. Its busy   *)
(* flag only delays that retry by one 10ms recheck; time is not modeled,   *)
(* so the flag is left out. ClosedEntryIdle shows that neither case arises *)
(* for the handles modeled here.                                           *)
(* Left out: caller cancellation, overlapping Shutdown calls, deadline     *)
(* errors, the 64-attempt bound, GPU placement and LRU order. Use one RAM  *)
(* budget, no foreign reservations and a snapshot of idle candidates.      *)
(* ExpiryRace separates the TTL miss from physical removal.                *)
(* SharedBudget splits evictOneIdle into the idle read, the budget probe   *)
(* at the first idle entry, the selection and the invalidation, so another *)
(* pool can reserve memory in between.                                     *)
(*                                                                         *)
(* Run:  the command is at the top of PoolEngine.cfg and PoolEngineLive.cfg *)
(***************************************************************************)
EXTENDS Integers, FiniteSets, Bags

CONSTANTS
    \* @type: Set(Str);
    Keys,                \* model keys
    \* @type: Set(Str);
    Clients,             \* concurrent callers of Acquire
    \* @type: Int;
    MaxItems,            \* Config.MaxItems
    \* @type: Int;
    Budget,              \* the resource manager's memory budget
    \* @type: Str -> Int;
    Size,                \* Size[k]: planned footprint of key k
    \* @type: Bool;
    TTL,                 \* positive TTL enables the ticket recheck timer
    \* @type: Bool;
    NativeUnloadCanFail, \* TRUE: model.Unload may fail after admission closes
    \* @type: Str;
    NoClient

ASSUME /\ MaxItems \in Nat \ {0}
       /\ Budget \in Nat
       /\ Size \in [Keys -> 1..Budget]   \* checkRequestFitsBudget rejects the rest
       /\ TTL \in BOOLEAN
       /\ NativeUnloadCanFail \in BOOLEAN
       /\ NoClient \notin Clients

VARIABLES
    \* @type: Set(Str);
    cache,     \* keys the cache returns on lookup
    \* @type: Str -> Int;
    live,      \* live[k]: native handles that exist for k and are not unloaded
    \* @type: Set(Str);
    zombie,    \* handles closed to admission after a failed native unload
    \* @type: Set(Str);
    tickets,   \* keys that have an entry in Pool.tickets
    \* @type: Set(Str);
    reserved,  \* the resource manager's reservations
    \* @type: Set(Str);
    loading,   \* Pool.loading: reserved through validation, not yet published
    \* @type: Int;
    items,     \* Pool.itemsInPool
    \* @type: Int;
    pending,   \* Pool.pendingLoads, including rejected handles awaiting cleanup
    \* @type: Set(Str);
    rejected,  \* validation failures and private late loads during shutdown
    \* @type: Str -> Int;
    active,    \* active[k]: ActiveStreams of the handle for k
    \* @type: Str -> Str;
    evState,   \* evState[k]: progress of the eviction callback for k
    \* @type: Str -> Str;
    evErr,     \* Pool.evictionErrs
    \* @type: Str -> Str;
    pc,        \* pc[c]: where client c is
    \* @type: Str -> Str;
    key,       \* key[c]: the key client c asked for
    \* @type: Str -> Str;
    victim,    \* victim[c]: the entry client c is waiting to see evicted
    \* @type: Str -> Str;
    watch,     \* watch[c]: the poolTicket c took a snapshot of.  "none": there
               \* was no ticket; "open": its done channel is open; "released":
               \* closed by releaseTicket; "busy" or "failed": closed by
               \* restoreAfterFailedEviction, which gives the key a new ticket
    \* @type: Str -> Bool;
    stale,     \* stale[c]: c holds a handle that has since closed admission
    \* @type: Str -> Str;
    lastErr,   \* error awaiting broadcast or returned to the caller
    \* @type: Set(Str);
    retried,   \* callers on their second DoChan
    \* @type: Str -> Str;
    leader,    \* leader[k]: the client running the shared load for k
    \* @type: Bool;
    shut,      \* Pool.shuttingDown
    \* @type: Str;
    spc        \* where Shutdown is

vars == <<cache, live, zombie, tickets, reserved, loading, items, pending, rejected, active,
          evState, evErr, pc, key, victim, watch, stale, lastErr, retried, leader, shut, spc>>

poolVars == <<cache, live, zombie, tickets, reserved, loading, items, pending, rejected, evState, evErr>>

\* Count Size[k] units for each reserved key, including unpublished loads.
Used == BagCardinality([k \in reserved |-> Size[k]])

\* Pool.loads counts leaders between beginLoad and deferred finishLoad.
\* Only the budget eviction path already holds a slot (hasSlot in Go).
HoldingSlot == {"budget", "budgetpick", "budgetinv", "budgetwait", "loading", "store"}
Loading == HoldingSlot \cup {"cleanup", "snap", "look", "prewait", "reserve",
                            "pick", "evinv", "evwait", "discard"}
InFlight == {c \in Clients : pc[c] \in Loading}
Acquiring == Loading \cup {"sf", "wait", "begin", "result", "failed", "check"}

Errors == {"none", "closed", "busy", "duplicate", "evict", "load", "unloaded"}

TypeOK ==
    /\ cache \subseteq Keys
    /\ live \in [Keys -> Nat]
    /\ zombie \subseteq Keys
    /\ tickets \subseteq Keys
    /\ reserved \subseteq Keys
    /\ loading \subseteq Keys
    /\ items \in Int
    /\ pending \in Nat
    /\ rejected \subseteq Keys
    /\ active \in [Keys -> Nat]
    /\ evState \in [Keys -> {"none", "queued", "unloading", "unloaded"}]
    /\ evErr \in [Keys -> {"none", "busy", "failed"}]
    /\ pc \in [Clients -> Acquiring \cup {"idle", "have", "using"}]
    /\ key \in [Clients -> Keys]
    /\ victim \in [Clients -> Keys]
    /\ watch \in [Clients -> {"none", "open", "released", "busy", "failed"}]
    /\ stale \in [Clients -> BOOLEAN]
    /\ lastErr \in [Clients -> Errors]
    /\ retried \subseteq Clients
    /\ leader \in [Keys -> Clients \cup {NoClient}]
    /\ shut \in BOOLEAN
    /\ spc \in {"run", "loads", "items", "ok", "err"}

Init ==
    /\ cache = {}
    /\ live = [k \in Keys |-> 0]
    /\ zombie = {}
    /\ tickets = {}
    /\ reserved = {}
    /\ loading = {}
    /\ items = 0
    /\ pending = 0
    /\ rejected = {}
    /\ active = [k \in Keys |-> 0]
    /\ evState = [k \in Keys |-> "none"]
    /\ evErr = [k \in Keys |-> "none"]
    /\ pc = [c \in Clients |-> "idle"]
    /\ key \in [Clients -> Keys]
    /\ victim = key
    /\ watch = [c \in Clients |-> "none"]
    /\ stale = [c \in Clients |-> FALSE]
    /\ lastErr = [c \in Clients |-> "none"]
    /\ retried = {}
    /\ leader = [k \in Keys |-> NoClient]
    /\ shut = FALSE
    /\ spc = "run"

-----------------------------------------------------------------------------
\* The load returns an error. The flight remains joinable until doCall
\* removes it and sends all the results under singleflight's mutex.
Fail(c, err) ==
    /\ pc' = [pc EXCEPT ![c] = "failed"]
    /\ lastErr' = [lastErr EXCEPT ![c] = err]
    /\ watch' = [watch EXCEPT ![c] = "none"]

Complete(c) ==
    LET k == key[c]
        waiters == {w \in Clients : pc[w] = "wait" /\ key[w] = k}
        group == {c} \cup waiters
    IN  /\ pc[c] \in {"result", "failed"}
        /\ pc' = [x \in Clients |->
                     IF x \notin group THEN pc[x]
                     ELSE IF pc[c] = "failed" THEN "idle" ELSE "check"]
        \* Track the original handle so a return without rechecking is detectable.
        /\ stale' = [x \in Clients |-> IF x \in group THEN stale[c] ELSE stale[x]]
        /\ lastErr' = [x \in Clients |-> IF x \in group THEN lastErr[c] ELSE lastErr[x]]
        /\ retried' = IF pc[c] = "failed" THEN retried \ group ELSE retried
        /\ leader' = [leader EXCEPT ![k] = NoClient]
        /\ UNCHANGED <<poolVars, active, key, victim, watch, shut, spc>>

\* Every caller, even a lone leader, checks shutdown and GetEntryQuietly.
\* A miss or a closed entry retries DoChan once, without repeating Start.
Recheck(c) ==
    /\ pc[c] = "check"
    \* A hit replaces the result with entry.Value. A miss discards it.
    /\ stale' = [stale EXCEPT ![c] = FALSE]
    /\ IF shut
       THEN /\ pc' = [pc EXCEPT ![c] = "idle"]
            /\ retried' = retried \ {c}
            /\ lastErr' = [lastErr EXCEPT ![c] = "closed"]
       ELSE IF key[c] \in cache \ zombie
       THEN /\ pc' = [pc EXCEPT ![c] = "have"]
            /\ retried' = retried \ {c}
            /\ UNCHANGED lastErr
       ELSE IF c \in retried
       THEN /\ pc' = [pc EXCEPT ![c] = "idle"]
            /\ retried' = retried \ {c}
            /\ lastErr' = [lastErr EXCEPT ![c] = "busy"]
       ELSE /\ pc' = [pc EXCEPT ![c] = "sf"]
            /\ retried' = retried \cup {c}
            /\ UNCHANGED lastErr
    /\ UNCHANGED <<poolVars, active, key, victim, watch, leader, shut, spc>>

\* Admission closes before native cleanup. Every caller that was given the
\* handle but has not been admitted yet now holds a handle that refuses work.
MarkStale(k) ==
    stale' = [x \in Clients |->
                IF key[x] = k /\ pc[x] \in {"result", "check", "have"} THEN TRUE ELSE stale[x]]

\* cache.Invalidate(k): the entry leaves the cache at once and the deletion
\* callback runs later on another goroutine.
Remove(k) ==
    /\ cache' = cache \ {k}
    /\ evState' = [evState EXCEPT ![k] = "queued"]

\* Clients that hold a snapshot of k's current ticket and wait on its done
\* channel: the leader of a load for k, or a caller evicting k.
Watchers(k) ==
    {w \in Clients : /\ watch[w] = "open"
                     /\ \/ pc[w] \in {"look", "prewait"} /\ key[w] = k
                        \/ pc[w] \in {"evwait", "budgetwait"} /\ victim[w] = k}

\* close(t.done) on k's current ticket.
CloseTicket(k, how) ==
    watch' = [w \in Clients |-> IF w \in Watchers(k) THEN how ELSE watch[w]]

-----------------------------------------------------------------------------
\* Acquire, first mutex section: refuse after shutdown, else look up the key.
Start(c, k) ==
    /\ pc[c] = "idle"
    /\ ~shut
    /\ key' = [key EXCEPT ![c] = k]
    /\ victim' = [victim EXCEPT ![c] = k]
    /\ lastErr' = [lastErr EXCEPT ![c] = "none"]
    /\ stale' = [stale EXCEPT ![c] = FALSE]
    /\ pc' = [pc EXCEPT ![c] = IF k \in cache \ zombie THEN "have" ELSE "sf"]
    /\ UNCHANGED <<poolVars, active, watch, retried, leader, shut, spc>>

\* loadGroup.DoChan: become the leader or wait for the load in flight.
Join(c) ==
    /\ pc[c] = "sf"
    /\ IF leader[key[c]] = NoClient
       THEN /\ leader' = [leader EXCEPT ![key[c]] = c]
            /\ pc' = [pc EXCEPT ![c] = "begin"]
       ELSE /\ pc' = [pc EXCEPT ![c] = "wait"]
            /\ UNCHANGED leader
    /\ UNCHANGED <<poolVars, active, key, victim, watch, stale, lastErr, retried, shut, spc>>

\* beginLoad.
Begin(c) ==
    /\ pc[c] = "begin"
    /\ IF shut THEN Fail(c, "closed")
       ELSE /\ pc' = [pc EXCEPT ![c] = IF key[c] \in rejected THEN "cleanup" ELSE "snap"]
            /\ UNCHANGED <<lastErr, watch>>
    /\ UNCHANGED <<poolVars, active, key, victim, stale, retried, leader, shut, spc>>

\* unloadRejected precedes the ticket snapshot. Only a successful unload
\* returns the reservation and the item slot. Failure leaves both for retry.
Cleanup(c) ==
    LET k == key[c]
    IN  /\ pc[c] \in {"cleanup", "discard"} /\ k \in rejected
        /\ \/ /\ rejected' = rejected \ {k}
              /\ live' = [live EXCEPT ![k] = @ - 1]
              /\ reserved' = reserved \ {k}
              /\ pending' = pending - 1
              /\ IF pc[c] = "discard" THEN Fail(c, "load")
                 ELSE /\ pc' = [pc EXCEPT ![c] = "snap"]
                      /\ UNCHANGED <<lastErr, watch>>
           \/ Fail(c, "load") /\ UNCHANGED <<rejected, live, reserved, pending>>
        /\ UNCHANGED <<cache, zombie, tickets, loading, items, active, evState, evErr,
                       key, victim, stale, retried, leader, shut, spc>>

\* The loop in the shared load, first half: c.ticket(key).
Snapshot(c) ==
    /\ pc[c] = "snap"
    /\ watch' = [watch EXCEPT ![c] = IF key[c] \in tickets THEN "open" ELSE "none"]
    /\ pc' = [pc EXCEPT ![c] = "look"]
    /\ UNCHANGED <<poolVars, active, key, victim, stale, lastErr, retried, leader, shut, spc>>

\* The loop, second half: GetIfPresent, handleReady and, for a closed hit,
\* ActiveStreams. Only the leader retires a closed hit, and only when it is
\* idle: Pool.invalidate is the next step (victim[c] still equals key[c]).
\* While calls are active it waits on the ticket snapshot and the recheck
\* timer, as a miss waits on the ticket. No ticket ends the loop.
Look(c) ==
    LET k == key[c]
    IN  /\ pc[c] = "look"
        /\ IF k \in cache \ zombie
           THEN /\ pc' = [pc EXCEPT ![c] = "result"]
                /\ watch' = [watch EXCEPT ![c] = "none"]
           ELSE IF k \in cache /\ active[k] = 0
           THEN /\ pc' = [pc EXCEPT ![c] = "evinv"]
                /\ watch' = [watch EXCEPT ![c] = "none"]
           ELSE /\ pc' = [pc EXCEPT ![c] = IF watch[c] = "none" THEN "reserve" ELSE "prewait"]
                /\ UNCHANGED watch
        /\ UNCHANGED <<poolVars, active, key, victim, stale, lastErr, retried, leader, shut, spc>>

\* Both t.done and the 10ms ticker recheck loadsCtx before looping.
Resume(c) ==
    /\ IF shut THEN Fail(c, "closed")
       ELSE /\ pc' = [pc EXCEPT ![c] = "snap"]
            /\ watch' = [watch EXCEPT ![c] = "none"]
            /\ UNCHANGED lastErr
    /\ UNCHANGED <<poolVars, active, key, victim, stale, retried, leader, shut, spc>>

\* A positive TTL or a closed entry that is still cached arms the 10ms
\* recheck. Otherwise passage of time alone cannot wake this select.
Tick(c) ==
    /\ pc[c] = "prewait"
    /\ IF TTL \/ key[c] \in cache THEN Resume(c) ELSE UNCHANGED vars

PreWait(c) ==
    \/ pc[c] = "prewait" /\ (watch[c] # "open" \/ shut) /\ Resume(c)
    \/ Tick(c)

\* Deferred releaseSlot on a failed reserveWithEviction.
ReserveFailed(c, err) ==
    /\ Fail(c, err)
    /\ pending' = IF pc[c] \in HoldingSlot THEN pending - 1 ELSE pending

\* The slot check holds ticketsMu, but the later search for an idle
\* victim does not. Entries may appear or disappear between the two.
TryReserveSlot(c) ==
    /\ pc[c] = "reserve"
    /\ IF items + pending >= MaxItems
       THEN /\ pc' = [pc EXCEPT ![c] = "pick"]
            /\ UNCHANGED pending
       ELSE /\ pending' = pending + 1
            /\ pc' = [pc EXCEPT ![c] = "budget"]
    /\ UNCHANGED <<cache, live, zombie, tickets, reserved, loading, items, rejected, active,
                   evState, evErr, key, victim, watch, stale, lastErr, retried, leader, shut, spc>>

\* evictOneIdle rechecks capacity before invalidating. At a cap hit it
\* takes the first idle entry when the load already fits the budget; the
\* probe and the selection read the same balances in this one step.
\* ReclaimCandidate prefers the smallest single fit; otherwise abstract
\* the coldest member of a feasible group by any idle candidate. No
\* eviction if all fall short.
PickVictim(c) ==
    LET idle == {v \in cache \ {key[c]} : active[v] = 0}
        deficit == Used + Size[key[c]] - Budget
        fit == {v \in idle : Size[v] >= deficit}
        choices == IF deficit <= 0 \/ fit = {} THEN idle
                   ELSE {v \in fit : \A w \in fit : Size[v] <= Size[w]}
        cap == pc[c] = "pick"
    IN  /\ pc[c] \in {"pick", "budgetpick"}
        /\ IF (IF cap THEN items + pending < MaxItems ELSE deficit <= 0)
           THEN /\ pc' = [pc EXCEPT ![c] = IF cap THEN "reserve" ELSE "budget"]
                /\ UNCHANGED <<pending, lastErr, watch, victim>>
           ELSE IF idle = {} \/ BagCardinality([v \in idle |-> Size[v]]) < deficit
           THEN /\ ReserveFailed(c, "busy")
                /\ UNCHANGED victim
           ELSE \E v \in choices :
                  /\ victim' = [victim EXCEPT ![c] = v]
                  /\ pc' = [pc EXCEPT ![c] = IF @ = "budgetpick" THEN "budgetinv" ELSE "evinv"]
                  /\ UNCHANGED <<pending, lastErr, watch>>
        /\ UNCHANGED <<cache, live, zombie, tickets, reserved, loading, items, rejected, active,
                       evState, evErr, key, stale, retried, leader, shut, spc>>

\* A budget miss keeps the slot across eviction and the next attempt.
Reserve(c) ==
    LET k == key[c]
    IN  /\ pc[c] = "budget"
        /\ IF k \in reserved
           THEN /\ ReserveFailed(c, "duplicate")      \* resman.ErrDuplicateKey
                /\ UNCHANGED <<victim, reserved, loading>>
           ELSE IF Used + Size[k] <= Budget
           THEN /\ reserved' = reserved \cup {k}
                /\ loading' = loading \cup {k}
                /\ pc' = [pc EXCEPT ![c] = "loading"]
                /\ UNCHANGED <<pending, victim, lastErr, watch>>
           ELSE /\ pc' = [pc EXCEPT ![c] = "budgetpick"]
                /\ UNCHANGED <<pending, victim, lastErr, watch, reserved, loading>>
        /\ UNCHANGED <<cache, live, zombie, tickets, items, rejected, active, evState,
                       evErr, key, stale, retried, leader, shut, spc>>

\* Pool.invalidate, called by InvalidateSync from evictOneIdle and by the
\* shared load for its own closed entry: clear the key's eviction error,
\* remove the entry, and take the ticket of the eviction this starts or
\* joins.  With no ticket InvalidateSync returns nil and the load's loop ends.
\* The victim was picked in an earlier step and may have left the cache.
EvictInvalidate(c) ==
    LET v == victim[c]
        held == pc[c] = "budgetinv"
    IN  /\ pc[c] \in {"evinv", "budgetinv"}
        /\ evErr' = [evErr EXCEPT ![v] = "none"]
        /\ IF v \in cache THEN Remove(v) ELSE UNCHANGED <<cache, evState>>
        /\ IF v \in tickets
           THEN /\ watch' = [watch EXCEPT ![c] = "open"]
                /\ pc' = [pc EXCEPT ![c] = IF held THEN "budgetwait" ELSE "evwait"]
                /\ UNCHANGED victim
           ELSE /\ watch' = [watch EXCEPT ![c] = "none"]
                /\ pc' = [pc EXCEPT ![c] = IF held THEN "budget" ELSE "reserve"]
                /\ victim' = [victim EXCEPT ![c] = key[c]]
        /\ UNCHANGED <<live, zombie, tickets, reserved, loading, items, pending, rejected, active,
                       key, stale, lastErr, retried, leader, shut, spc>>

\* The select in InvalidateSync: the ticket's done channel or the load
\* context, which Shutdown cancels.  Go picks either case when both are ready.
\* The shared load waits the same way for the entry it retires, and then
\* loops: a release leaves it nothing to find, ErrModelInUse sends it back
\* to wait for the calls, and only another unload error ends the flight.
\* It checks loadsCtx again before it loops.
EvictWait(c) ==
    LET retire == pc[c] = "evwait" /\ victim[c] = key[c]
    IN  /\ pc[c] \in {"evwait", "budgetwait"}
        /\ victim' = [victim EXCEPT ![c] = key[c]]
        /\ \/ /\ ~retire /\ watch[c] = "released"
              /\ pc' = [pc EXCEPT ![c] = IF @ = "budgetwait" THEN "budget" ELSE "reserve"]
              /\ watch' = [watch EXCEPT ![c] = "none"]
              /\ UNCHANGED <<pending, lastErr>>
           \/ /\ retire /\ watch[c] \in {"released", "busy"} /\ ~shut
              /\ pc' = [pc EXCEPT ![c] = "snap"]
              /\ watch' = [watch EXCEPT ![c] = "none"]
              /\ UNCHANGED <<pending, lastErr>>
           \/ ~retire /\ watch[c] = "busy" /\ ReserveFailed(c, "busy")
           \/ watch[c] = "failed" /\ ReserveFailed(c, "evict")
           \/ shut /\ ReserveFailed(c, "closed")
        /\ UNCHANGED <<cache, live, zombie, tickets, reserved, loading, items, rejected, active,
                       evState, evErr, key, stale, retried, leader, shut, spc>>

\* On failure the loading record, reservation and slot go together under
\* ticketsMu, just as they did when the reservation was recorded.
Load(c) ==
    LET k == key[c]
    IN  /\ pc[c] = "loading"
        /\ \/ /\ live' = [live EXCEPT ![k] = @ + 1]
              /\ pc' = [pc EXCEPT ![c] = "store"]
              /\ UNCHANGED <<reserved, loading, pending, lastErr, watch>>
           \/ /\ reserved' = reserved \ {k}
              /\ loading' = loading \ {k}
              /\ pending' = pending - 1
              /\ Fail(c, "load")
              /\ UNCHANGED live
        /\ UNCHANGED <<cache, zombie, tickets, items, rejected, active, evState,
                       evErr, key, victim, stale, retried, leader, shut, spc>>

\* Move the private handle from loading to rejected before unloadRejected.
ValidationFailed(c) ==
    LET k == key[c]
    IN  /\ pc[c] = "store"
        /\ loading' = loading \ {k}
        /\ rejected' = rejected \cup {k}
        /\ pc' = [pc EXCEPT ![c] = "discard"]
        /\ UNCHANGED <<cache, live, zombie, tickets, reserved, items, pending, active, evState,
                       evErr, key, victim, watch, stale, lastErr, retried, leader, shut, spc>>

\* storeLoaded under lifecycleMu and ticketsMu: publish or leave the late
\* load private, with its pending slot and reservation, for shutdown cleanup.
Store(c) ==
    LET k == key[c]
    IN  /\ pc[c] = "store"
        /\ loading' = loading \ {k}
        /\ IF shut
           THEN /\ rejected' = rejected \cup {k}
                /\ Fail(c, "closed")
                /\ UNCHANGED <<cache, tickets, items, pending>>
           ELSE /\ tickets' = tickets \cup {k}
                /\ cache' = cache \cup {k}
                /\ items' = items + 1
                /\ pending' = pending - 1
                /\ pc' = [pc EXCEPT ![c] = "result"]
                /\ UNCHANGED <<rejected, lastErr, watch>>
        /\ UNCHANGED <<live, zombie, reserved, active, evState, evErr,
                       key, victim, stale, retried, leader, shut, spc>>

\* acquireAdmission: an unloaded handle refuses, a loaded one counts the caller.
Admit(c) ==
    /\ pc[c] = "have"
    /\ IF stale[c] \/ key[c] \in zombie
       THEN /\ pc' = [pc EXCEPT ![c] = "idle"]
            /\ lastErr' = [lastErr EXCEPT ![c] = "unloaded"]
            /\ UNCHANGED active
       ELSE /\ pc' = [pc EXCEPT ![c] = "using"]
            /\ active' = [active EXCEPT ![key[c]] = @ + 1]
            /\ UNCHANGED lastErr
    /\ UNCHANGED <<poolVars, key, victim, watch, stale, retried, leader, shut, spc>>

\* releaseAdmission.
Release(c) ==
    /\ pc[c] = "using"
    /\ active' = [active EXCEPT ![key[c]] = @ - 1]
    /\ pc' = [pc EXCEPT ![c] = "idle"]
    /\ UNCHANGED <<poolVars, key, victim, watch, stale, lastErr, retried, leader, shut, spc>>

-----------------------------------------------------------------------------
\* Pool.Invalidate and idle expiry (TTL). Here a miss due to expiry means
\* removal; ExpiryRace separates loss of visibility from physical removal.
Invalidate(k) ==
    /\ k \in cache
    /\ Remove(k)
    /\ evErr' = [evErr EXCEPT ![k] = "none"]
    /\ UNCHANGED <<live, zombie, tickets, reserved, loading, items, pending, rejected, active,
                   pc, key, victim, watch, stale, lastErr, retried, leader, shut, spc>>

\* The cache holds more than MaximumSize entries and drops one of its choice.
Overflow(k) ==
    /\ Cardinality(cache) > MaxItems
    /\ k \in cache
    /\ Remove(k)
    /\ UNCHANGED <<live, zombie, tickets, reserved, loading, items, pending, rejected, active,
                   evErr, pc, key, victim, watch, stale, lastErr, retried, leader, shut, spc>>

\* restoreAfterFailedEviction, one section under ticketsMu: the entry goes
\* back into the cache, the error is recorded, and the old ticket is closed
\* with the error while a new one takes its place with the same reservation.
Restore(k, err) ==
    /\ cache' = cache \cup {k}
    /\ evErr' = [evErr EXCEPT ![k] = err]
    /\ evState' = [evState EXCEPT ![k] = "none"]
    /\ IF k \in tickets THEN CloseTicket(k, err) ELSE UNCHANGED watch

\* Kronk.UnloadIfIdle checks active use and closes admission under one
\* lock. Include the callback's earlier busy refusal in the same branch.
EvictRun(k) ==
    /\ evState[k] = "queued"
    /\ IF active[k] > 0
       THEN Restore(k, "busy") /\ UNCHANGED stale
       ELSE /\ MarkStale(k)
            /\ evState' = [evState EXCEPT ![k] = "unloading"]
            /\ UNCHANGED <<cache, evErr, watch>>
    /\ UNCHANGED <<live, zombie, tickets, reserved, loading, items, pending, rejected, active, pc, key,
                   victim, lastErr, retried, leader, shut, spc>>

\* A failed native cleanup leaves admission closed. The restored handle
\* retains its reservation and can be evicted again, not served by Acquire.
EvictFinish(k) ==
    /\ evState[k] = "unloading"
    /\ \/ /\ live' = [live EXCEPT ![k] = @ - 1]
          /\ zombie' = zombie \ {k}
          /\ evState' = [evState EXCEPT ![k] = "unloaded"]
          /\ UNCHANGED <<cache, evErr, watch>>
       \/ /\ NativeUnloadCanFail
          /\ zombie' = zombie \cup {k}
          /\ Restore(k, "failed")
          /\ UNCHANGED live
    /\ UNCHANGED <<tickets, reserved, loading, items, pending, rejected, active, pc, key,
                   victim, stale, lastErr, retried, leader, shut, spc>>

\* The eviction callback: releaseTicket, one section under ticketsMu.  The
\* reservation, the item count, the ticket and the key's eviction error go
\* together, and then the ticket's done channel is closed.
EvictRelease(k) ==
    /\ evState[k] = "unloaded"
    /\ IF k \in tickets
       THEN /\ tickets' = tickets \ {k}
            /\ reserved' = reserved \ {k}
            /\ items' = items - 1
            /\ evErr' = [evErr EXCEPT ![k] = "none"]
            /\ CloseTicket(k, "released")
       ELSE UNCHANGED <<tickets, reserved, items, evErr, watch>>
    /\ evState' = [evState EXCEPT ![k] = "none"]
    /\ UNCHANGED <<cache, live, zombie, loading, pending, rejected, active, pc, key, victim,
                   stale, lastErr, retried, leader, shut, spc>>

-----------------------------------------------------------------------------
RemoveAll ==
    /\ cache' = {}
    /\ evState' = [k \in Keys |-> IF k \in cache THEN "queued" ELSE evState[k]]

\* Shutdown retries both restored entries and rejected loads after an
\* error. Keep admission closed, clear eviction errors and invalidate all.
ShutdownBegin ==
    /\ spc \in {"run", "err"}
    /\ shut' = TRUE
    /\ evErr' = [k \in Keys |-> "none"]
    /\ RemoveAll
    /\ spc' = "loads"
    /\ UNCHANGED <<live, zombie, tickets, reserved, loading, items, pending, rejected, active,
                   pc, key, victim, watch, stale, lastErr, retried, leader>>

\* The cleanup worker waits for loads even if the caller stops waiting.
\* No new load can inspect or change them; model the serialized sweep by
\* choosing which unloads succeed. A later Shutdown can retry the rest.
ShutdownLoadsDone ==
    /\ spc = "loads"
    /\ InFlight = {}
    /\ \E cleaned \in SUBSET rejected :
         /\ rejected' = rejected \ cleaned
         /\ live' = [k \in Keys |-> IF k \in cleaned THEN live[k] - 1 ELSE live[k]]
         /\ reserved' = reserved \ cleaned
         /\ pending' = pending - Cardinality(cleaned)
         /\ spc' = IF cleaned = rejected THEN "items" ELSE "err"
    /\ UNCHANGED <<cache, zombie, tickets, loading, items, active, evState, evErr, pc, key, victim, watch,
                   stale, lastErr, retried, leader, shut>>

\* retryIdleEvictions retries busy restorations when idle. Only a native
\* failure ends the drain with an error. The callback checks idle again.
RetryIdle(k) ==
    /\ spc = "items" /\ evErr[k] = "busy" /\ active[k] = 0
    /\ Invalidate(k)

ShutdownDrain ==
    /\ spc = "items"
    /\ \/ items <= 0 /\ spc' = "ok"
       \/ items > 0 /\ (\E k \in Keys : evErr[k] = "failed") /\ spc' = "err"
    /\ UNCHANGED <<poolVars, active, pc, key, victim, watch, stale, lastErr, retried, leader, shut>>

-----------------------------------------------------------------------------
ClientStep(c) ==
    \/ Join(c) \/ Begin(c) \/ Cleanup(c) \/ Snapshot(c) \/ Look(c) \/ PreWait(c)
    \/ TryReserveSlot(c) \/ Reserve(c) \/ PickVictim(c) \/ EvictInvalidate(c) \/ EvictWait(c)
    \/ Load(c) \/ ValidationFailed(c) \/ Store(c) \/ Complete(c)
    \/ Recheck(c) \/ Admit(c) \/ Release(c)

CallbackStep(k) == EvictRun(k) \/ EvictFinish(k) \/ EvictRelease(k)

ShutdownStep == ShutdownLoadsDone \/ ShutdownDrain \/ \E k \in Keys : RetryIdle(k)

Next ==
    \/ \E c \in Clients : ClientStep(c) \/ \E k \in Keys : Start(c, k)
    \/ \E k \in Keys : CallbackStep(k) \/ Invalidate(k) \/ Overflow(k)
    \/ ShutdownBegin
    \/ ShutdownStep

\* Code that has started keeps running.  New requests, invalidation and the
\* start of shutdown are up to the environment and may never happen.
Fairness ==
    /\ \A c \in Clients : WF_vars(ClientStep(c))
    /\ \A k \in Keys : WF_vars(CallbackStep(k)) /\ WF_vars(Overflow(k))
    /\ WF_vars(ShutdownStep)

Spec == Init /\ [][Next]_vars /\ Fairness

-----------------------------------------------------------------------------
(* Safety.  Each of these must hold in every reachable state. *)

\* One key never has two native handles.
SingleLiveHandle == \A k \in Keys : live[k] <= 1

\* 20.5.2: "Do not report available memory while the backend still owns it."
MemoryAccounted == \A k \in Keys : live[k] > 0 => k \in reserved

\* The budget is never oversubscribed.
BudgetRespected == Used <= Budget

\* A pool ticket always stands for a reservation.
TicketsReserved == tickets \subseteq reserved

\* A ticket belongs to an entry that is cached or on its way out.  The
\* shared load relies on this: it waits on the ticket of a key it did not
\* find in the cache, and only the eviction callback closes that ticket.
TicketHasOwner == \A k \in tickets : k \in cache \/ evState[k] # "none"

\* A done channel that somebody waits on gets closed: it is the current
\* ticket of an entry whose eviction callback has yet to finish.
WatchedTicketIsLeaving ==
    \A c \in Clients :
        /\ pc[c] = "prewait" /\ watch[c] = "open"
             => key[c] \in tickets /\ evState[key[c]] # "none"
        /\ pc[c] \in {"evwait", "budgetwait"} /\ watch[c] = "open"
             => victim[c] \in tickets /\ evState[victim[c]] # "none"

\* 20.5.2: "If a load fails ... clean up the unpublished handle and
\* reservation."  A reservation always has an owner: a load in flight, a
\* live handle, or an eviction callback that has not released it yet.
NoOrphanReservation ==
    \A k \in reserved :
        \/ live[k] > 0
        \/ evState[k] # "none"
        \/ \E c \in Clients : key[c] = k /\ pc[c] \in {"loading", "store"}

\* 20.5.3: active use keeps the context alive.
NoUseAfterUnload ==
    \A c \in Clients : pc[c] = "using" =>
        live[key[c]] > 0 /\ key[c] \notin zombie /\ evState[key[c]] # "unloading"

\* 20.5.2: "publish only a fully initialized, validated handle."
CacheHoldsLiveHandles == \A k \in cache : live[k] > 0 /\ evState[k] = "none"

\* Config.MaxItems bounds the handles that exist at once.
CapRespected == Cardinality({k \in Keys : live[k] > 0}) <= MaxItems

\* Every pending slot belongs to a load or a rejected handle. Check this
\* independently of live handles: a slot is taken even before native load.
SlotsAccounted ==
    /\ pending = Cardinality({c \in Clients : pc[c] \in HoldingSlot}) + Cardinality(rejected)
    /\ items + pending <= MaxItems
    /\ rejected \cap tickets = {}
    /\ \A k \in rejected : live[k] > 0 /\ k \in reserved /\ k \notin cache

\* StatusSnapshot under ticketsMu: every reservation has exactly one
\* owner, and a reserved load remains visible through validation.
LoadingAccounted ==
    /\ loading = {key[c] : c \in {w \in Clients : pc[w] \in {"loading", "store"}}}
    /\ loading \cap (tickets \cup rejected) = {}
    /\ reserved = loading \cup tickets \cup rejected

\* Raw cache visibility, including GetExisting, not the Acquire contract.
NoZombieInCache == cache \cap zombie = {}

\* A closed Kronk handle has no calls: acquireAdmission refuses once the
\* handle leaves modelReady, and UnloadIfIdle closes it only when idle. So
\* the shared load never has calls to wait for here, and the entry it
\* retires is never refused as in use. The handle whose engine ended under
\* its callers is in batchseq/DeadEngine and speech/DeadSpeech.
\* https://github.com/ardanlabs/kronk/issues/1349
ClosedEntryIdle == \A k \in zombie : active[k] = 0

\* Neither the leader nor the caller can take a closed cache hit. Shutdown
\* bars new publication and final delivery, not restoration for cleanup.
\* Test the instant of the readiness check; the handle is not a lease.
AcquireReadyStep ==
    /\ shut => tickets' \subseteq tickets
    /\ \A c \in Clients :
        /\ pc[c] = "look" /\ pc'[c] = "result" => key[c] \in cache \ zombie
        /\ pc[c] # "have" /\ pc'[c] = "have" =>
             ~shut /\ key'[c] \in cache \ zombie /\ ~stale'[c] /\ live[key'[c]] > 0

AcquireReady == [][AcquireReadyStep]_vars

\* Acquire never fails with an internal bookkeeping error.
NoDuplicateKeyError == \A c \in Clients : lastErr[c] # "duplicate"

\* A handle returned by Acquire can be used.  The manual says a returned
\* handle is not a lease, so this is expected to fail; the trace shows the
\* shortest way a request is handed a handle that then refuses it.
AcquiredHandleUsable == \A c \in Clients : lastErr[c] # "unloaded"

\* A successful Shutdown leaves nothing loaded and nothing reserved.
ShutdownReleasesAll ==
    spc = "ok" => /\ \A k \in Keys : live[k] = 0
                  /\ reserved = {}

\* itemsInPool counts the tickets: storeLoaded and releaseTicket change the
\* two in one step.
CounterMatchesTickets == items = Cardinality(tickets)

\* With no eviction in motion, the counter matches the cache.
CounterMatchesCache ==
    (\A k \in Keys : evState[k] = "none") => items = Cardinality(cache)

-----------------------------------------------------------------------------
(* Liveness.  Checked under Fairness. *)

\* A caller waiting for an eviction is not left waiting.  The code bounds
\* both waits with the 60 second maxEvictionWait; this checks it is never
\* needed.
EvictWaitEnds == \A c \in Clients : pc[c] \in {"evwait", "budgetwait"}
                                   ~> pc[c] \notin {"evwait", "budgetwait"}
UnloadWaitEnds == \A c \in Clients : pc[c] = "prewait" ~> pc[c] # "prewait"

\* Every request that entered Acquire gets an answer.
\*
\* This does not hold in the model.  With a tight cap or budget, a caller
\* loading one key can be kept out forever by callers that keep reloading
\* another: each reload refills the pool just before the next attempt.  The
\* code ends this with an error after 64 attempts (maxAttempts), which the
\* model leaves out.  PoolEngineKnown.cfg lists it.
AcquireReturns == \A c \in Clients : pc[c] \in Acquiring ~> pc[c] \in {"idle", "have"}

\* Once Shutdown starts it finishes.
ShutdownEnds == spc = "loads" ~> spc \in {"ok", "err"}
=============================================================================
