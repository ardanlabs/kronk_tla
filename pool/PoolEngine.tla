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
(* Left out on purpose: which idle entry the policy prefers (any idle      *)
(* entry may be chosen), GPU devices (one budget), wall-clock timeouts     *)
(* (the 60 second maxEvictionWait among them; the liveness rules check     *)
(* that it is never needed), and a caller that stops waiting for a shared  *)
(* load.                                                                   *)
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
    NativeUnloadCanFail, \* TRUE: model.Unload may fail after the handle is marked unloaded
    \* @type: Str;
    NoClient

ASSUME /\ MaxItems \in Nat \ {0}
       /\ Budget \in Nat
       /\ Size \in [Keys -> 1..Budget]   \* checkRequestFitsBudget rejects the rest
       /\ NativeUnloadCanFail \in BOOLEAN
       /\ NoClient \notin Clients

VARIABLES
    \* @type: Set(Str);
    cache,     \* keys the cache returns on lookup
    \* @type: Str -> Int;
    live,      \* live[k]: native handles that exist for k and are not unloaded
    \* @type: Set(Str);
    zombie,    \* keys whose handle is marked unloaded but whose native unload failed
    \* @type: Set(Str);
    tickets,   \* keys that have an entry in Pool.tickets
    \* @type: Set(Str);
    reserved,  \* the resource manager's reservations
    \* @type: Int;
    items,     \* Pool.itemsInPool
    \* @type: Str -> Int;
    active,    \* active[k]: ActiveStreams of the handle for k
    \* @type: Str -> Str;
    evState,   \* evState[k]: progress of the eviction callback for k
    \* @type: Str -> Bool;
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
               \* closed by releaseTicket; "failed": closed with an error by
               \* restoreAfterFailedEviction, which gives the key a new ticket
    \* @type: Str -> Bool;
    stale,     \* stale[c]: c holds a handle that has since been unloaded
    \* @type: Str -> Str;
    lastErr,   \* lastErr[c]: why c's last request failed
    \* @type: Str -> Str;
    leader,    \* leader[k]: the client running the shared load for k
    \* @type: Bool;
    shut,      \* Pool.shuttingDown
    \* @type: Str;
    spc        \* where Shutdown is

vars == <<cache, live, zombie, tickets, reserved, items, active, evState,
          evErr, pc, key, victim, watch, stale, lastErr, leader, shut, spc>>

poolVars == <<cache, live, zombie, tickets, reserved, items, evState, evErr>>

\* Count Size[k] units for each reserved key, including unpublished loads.
Used == BagCardinality([k \in reserved |-> Size[k]])

\* Clients inside the shared load function (Pool.loads counts them).
InFlight == {c \in Clients : pc[c] \in {"snap", "look", "prewait", "reserve", "evinv",
                                        "evwait", "loading", "store", "reject"}}

Errors == {"none", "closed", "busy", "duplicate", "evict", "load", "unloaded"}

TypeOK ==
    /\ cache \subseteq Keys
    /\ live \in [Keys -> Nat]
    /\ zombie \subseteq Keys
    /\ tickets \subseteq Keys
    /\ reserved \subseteq Keys
    /\ items \in Int
    /\ active \in [Keys -> Nat]
    /\ evState \in [Keys -> {"none", "queued", "unloaded"}]
    /\ evErr \in [Keys -> BOOLEAN]
    /\ pc \in [Clients -> {"idle", "sf", "wait", "begin", "snap", "look", "prewait",
                           "reserve", "evinv", "evwait", "loading", "store",
                           "reject", "have", "using"}]
    /\ key \in [Clients -> Keys]
    /\ victim \in [Clients -> Keys]
    /\ watch \in [Clients -> {"none", "open", "released", "failed"}]
    /\ stale \in [Clients -> BOOLEAN]
    /\ lastErr \in [Clients -> Errors]
    /\ leader \in [Keys -> Clients \cup {NoClient}]
    /\ shut \in BOOLEAN
    /\ spc \in {"run", "loads", "items", "ok", "err"}

Init ==
    /\ cache = {}
    /\ live = [k \in Keys |-> 0]
    /\ zombie = {}
    /\ tickets = {}
    /\ reserved = {}
    /\ items = 0
    /\ active = [k \in Keys |-> 0]
    /\ evState = [k \in Keys |-> "none"]
    /\ evErr = [k \in Keys |-> FALSE]
    /\ pc = [c \in Clients |-> "idle"]
    /\ key \in [Clients -> Keys]
    /\ victim \in [Clients -> Keys]
    /\ watch = [c \in Clients |-> "none"]
    /\ stale = [c \in Clients |-> FALSE]
    /\ lastErr = [c \in Clients |-> "none"]
    /\ leader = [k \in Keys |-> NoClient]
    /\ shut = FALSE
    /\ spc = "run"

-----------------------------------------------------------------------------
\* The shared load for key[c] returns.  The leader and every caller waiting
\* on the same key receive the same result (singleflight).
Deliver(c, ok, err, retired) ==
    LET k     == key[c]
        group == {c} \cup {w \in Clients : pc[w] = "wait" /\ key[w] = k}
    IN  /\ pc' = [x \in Clients |->
                    IF x \in group THEN (IF ok THEN "have" ELSE "idle") ELSE pc[x]]
        /\ stale' = [x \in Clients |->
                       IF x \in group THEN (ok /\ retired) ELSE stale[x]]
        /\ lastErr' = [x \in Clients |-> IF x \in group THEN err ELSE lastErr[x]]
        /\ leader' = [leader EXCEPT ![k] = NoClient]
        /\ watch' = [watch EXCEPT ![c] = "none"]

Finish(c, ok, err) == Deliver(c, ok, err, stale[c])

\* The handle for k is marked unloaded.  Every caller that was given it but
\* has not been admitted yet now holds a handle that refuses work.
MarkStale(k) ==
    stale' = [x \in Clients |->
                IF key[x] = k /\ pc[x] = "have" THEN TRUE ELSE stale[x]]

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
                        \/ pc[w] = "evwait" /\ victim[w] = k}

\* close(t.done) on k's current ticket.
CloseTicket(k, how) ==
    watch' = [w \in Clients |-> IF w \in Watchers(k) THEN how ELSE watch[w]]

-----------------------------------------------------------------------------
\* Acquire, first mutex section: refuse after shutdown, else look up the key.
Start(c, k) ==
    /\ pc[c] = "idle"
    /\ ~shut
    /\ key' = [key EXCEPT ![c] = k]
    /\ lastErr' = [lastErr EXCEPT ![c] = "none"]
    /\ stale' = [stale EXCEPT ![c] = FALSE]
    /\ pc' = [pc EXCEPT ![c] = IF k \in cache THEN "have" ELSE "sf"]
    /\ UNCHANGED <<poolVars, active, victim, watch, leader, shut, spc>>

\* loadGroup.DoChan: become the leader or wait for the load in flight.
Join(c) ==
    /\ pc[c] = "sf"
    /\ IF leader[key[c]] = NoClient
       THEN /\ leader' = [leader EXCEPT ![key[c]] = c]
            /\ pc' = [pc EXCEPT ![c] = "begin"]
       ELSE /\ pc' = [pc EXCEPT ![c] = "wait"]
            /\ UNCHANGED leader
    /\ UNCHANGED <<poolVars, active, key, victim, watch, stale, lastErr, shut, spc>>

\* beginLoad.
Begin(c) ==
    /\ pc[c] = "begin"
    /\ IF shut THEN Finish(c, FALSE, "closed")
       ELSE /\ pc' = [pc EXCEPT ![c] = "snap"]
            /\ UNCHANGED <<stale, lastErr, leader, watch>>
    /\ UNCHANGED <<poolVars, active, key, victim, shut, spc>>

\* The loop in the shared load, first half: c.ticket(key).
Snapshot(c) ==
    /\ pc[c] = "snap"
    /\ watch' = [watch EXCEPT ![c] = IF key[c] \in tickets THEN "open" ELSE "none"]
    /\ pc' = [pc EXCEPT ![c] = "look"]
    /\ UNCHANGED <<poolVars, active, key, victim, stale, lastErr, leader, shut, spc>>

\* The loop in the shared load, second half: the cache lookup.  A miss with
\* a ticket means the previous handle is still being evicted.
Look(c) ==
    /\ pc[c] = "look"
    /\ IF key[c] \in cache THEN Finish(c, TRUE, "none")
       ELSE /\ pc' = [pc EXCEPT ![c] = IF watch[c] = "none" THEN "reserve" ELSE "prewait"]
            /\ UNCHANGED <<stale, lastErr, leader, watch>>
    /\ UNCHANGED <<poolVars, active, key, victim, shut, spc>>

\* The select in the shared load: the ticket's done channel or the end of
\* the pool.  Go picks either case when both are ready.
PreWait(c) ==
    /\ pc[c] = "prewait"
    /\ \/ /\ watch[c] # "open"
          /\ IF shut THEN Finish(c, FALSE, "closed")
             ELSE /\ pc' = [pc EXCEPT ![c] = "snap"]
                  /\ watch' = [watch EXCEPT ![c] = "none"]
                  /\ UNCHANGED <<stale, lastErr, leader>>
       \/ shut /\ Finish(c, FALSE, "closed")
    /\ UNCHANGED <<poolVars, active, key, victim, shut, spc>>

\* evictOneIdle up to the call of InvalidateSync: pick an idle entry.
PickVictim(c) ==
    LET idle == {v \in cache \ {key[c]} : active[v] = 0}
    IN  IF idle = {}
        THEN /\ Finish(c, FALSE, "busy")
             /\ UNCHANGED victim
        ELSE \E v \in idle :
               /\ victim' = [victim EXCEPT ![c] = v]
               /\ pc' = [pc EXCEPT ![c] = "evinv"]
               /\ UNCHANGED <<stale, lastErr, leader, watch>>

\* One pass of the loop in reserveWithEviction.
Reserve(c) ==
    LET k == key[c]
    IN  /\ pc[c] = "reserve"
        /\ IF items >= MaxItems
           THEN PickVictim(c) /\ UNCHANGED reserved
           ELSE IF k \in reserved
           THEN /\ Finish(c, FALSE, "duplicate")      \* resman.ErrDuplicateKey
                /\ UNCHANGED <<victim, reserved>>
           ELSE IF Used + Size[k] <= Budget
           THEN /\ reserved' = reserved \cup {k}
                /\ pc' = [pc EXCEPT ![c] = "loading"]
                /\ UNCHANGED <<victim, stale, lastErr, leader, watch>>
           ELSE PickVictim(c) /\ UNCHANGED reserved
        /\ UNCHANGED <<cache, live, zombie, tickets, items, active, evState, evErr,
                       key, shut, spc>>

\* Pool.invalidate, called by InvalidateSync from evictOneIdle: clear the
\* key's eviction error, remove the entry, and take the ticket of the
\* eviction this starts or joins.  With no ticket InvalidateSync returns nil.
\* The victim was picked in an earlier step and may have left the cache.
EvictInvalidate(c) ==
    LET v == victim[c]
    IN  /\ pc[c] = "evinv"
        /\ evErr' = [evErr EXCEPT ![v] = FALSE]
        /\ IF v \in cache THEN Remove(v) ELSE UNCHANGED <<cache, evState>>
        /\ IF v \in tickets
           THEN /\ watch' = [watch EXCEPT ![c] = "open"]
                /\ pc' = [pc EXCEPT ![c] = "evwait"]
           ELSE /\ watch' = [watch EXCEPT ![c] = "none"]
                /\ pc' = [pc EXCEPT ![c] = "reserve"]
        /\ UNCHANGED <<live, zombie, tickets, reserved, items, active, key, victim,
                       stale, lastErr, leader, shut, spc>>

\* The select in InvalidateSync: the ticket's done channel or the load
\* context, which Shutdown cancels.  Go picks either case when both are ready.
EvictWait(c) ==
    /\ pc[c] = "evwait"
    /\ \/ /\ watch[c] = "released"
          /\ pc' = [pc EXCEPT ![c] = "reserve"]
          /\ watch' = [watch EXCEPT ![c] = "none"]
          /\ UNCHANGED <<stale, lastErr, leader>>
       \/ watch[c] = "failed" /\ Finish(c, FALSE, "evict")
       \/ shut /\ Finish(c, FALSE, "closed")
    /\ UNCHANGED <<poolVars, active, key, victim, shut, spc>>

\* loader.Load and Validate.  A failure releases the reservation.
Load(c) ==
    LET k == key[c]
    IN  /\ pc[c] = "loading"
        /\ \/ /\ live' = [live EXCEPT ![k] = @ + 1]
              /\ pc' = [pc EXCEPT ![c] = "store"]
              /\ UNCHANGED <<reserved, stale, lastErr, leader, watch>>
           \/ /\ reserved' = reserved \ {k}
              /\ Finish(c, FALSE, "load")
              /\ UNCHANGED live
        /\ UNCHANGED <<cache, zombie, tickets, items, active, evState, evErr,
                       key, victim, shut, spc>>

\* storeLoaded, one section under lifecycleMu and ticketsMu: a new ticket,
\* cache.Set and itemsInPool.Add(1).
StoreLoaded(c) ==
    LET k == key[c]
    IN  /\ pc[c] = "store"
        /\ tickets' = tickets \cup {k}
        /\ cache' = cache \cup {k}
        /\ items' = items + 1
        /\ UNCHANGED <<live, zombie, reserved, active, evState, evErr,
                       key, victim, shut, spc>>

\* Here publication and singleflight completion are one step. LateJoin
\* separates them so a new caller can join after the handle is retired.
Store(c) ==
    /\ StoreLoaded(c)
    /\ IF shut
       THEN /\ pc' = [pc EXCEPT ![c] = "reject"]
            /\ UNCHANGED <<stale, lastErr, leader, watch>>
       ELSE Finish(c, TRUE, "none")

\* A handle stored after shutdown began is invalidated and never returned.
Reject(c) ==
    LET k == key[c]
    IN  /\ pc[c] = "reject"
        /\ IF k \in cache THEN Remove(k) ELSE UNCHANGED <<cache, evState>>
        /\ Finish(c, FALSE, "closed")
        /\ UNCHANGED <<live, zombie, tickets, reserved, items, active, evErr,
                       key, victim, shut, spc>>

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
    /\ UNCHANGED <<poolVars, key, victim, watch, stale, leader, shut, spc>>

\* releaseAdmission.
Release(c) ==
    /\ pc[c] = "using"
    /\ active' = [active EXCEPT ![key[c]] = @ - 1]
    /\ pc' = [pc EXCEPT ![c] = "idle"]
    /\ UNCHANGED <<poolVars, key, victim, watch, stale, lastErr, leader, shut, spc>>

-----------------------------------------------------------------------------
\* Pool.Invalidate and idle expiry (TTL). Here a miss due to expiry means
\* removal; ExpiryRace separates loss of visibility from physical removal.
Invalidate(k) ==
    /\ k \in cache
    /\ Remove(k)
    /\ evErr' = [evErr EXCEPT ![k] = FALSE]
    /\ UNCHANGED <<live, zombie, tickets, reserved, items, active, pc, key,
                   victim, watch, stale, lastErr, leader, shut, spc>>

\* The cache holds more than MaximumSize entries and drops one of its choice.
Overflow(k) ==
    /\ Cardinality(cache) > MaxItems
    /\ k \in cache
    /\ Remove(k)
    /\ UNCHANGED <<live, zombie, tickets, reserved, items, active, evErr, pc,
                   key, victim, watch, stale, lastErr, leader, shut, spc>>

\* restoreAfterFailedEviction, one section under ticketsMu: the entry goes
\* back into the cache, the error is recorded, and the old ticket is closed
\* with the error while a new one takes its place with the same reservation.
Restore(k) ==
    /\ cache' = cache \cup {k}
    /\ evErr' = [evErr EXCEPT ![k] = TRUE]
    /\ evState' = [evState EXCEPT ![k] = "none"]
    /\ IF k \in tickets THEN CloseTicket(k, "failed") ELSE UNCHANGED watch

\* The eviction callback through Unload.  Kronk.Unload marks the handle
\* unloaded only while no stream is active, under the lock admission takes.
EvictRun(k) ==
    /\ evState[k] = "queued"
    /\ IF active[k] > 0 \/ k \in zombie
       THEN Restore(k) /\ UNCHANGED <<live, zombie, stale>>
       ELSE \/ /\ live' = [live EXCEPT ![k] = @ - 1]
               /\ MarkStale(k)
               /\ evState' = [evState EXCEPT ![k] = "unloaded"]
               /\ UNCHANGED <<cache, zombie, evErr, watch>>
            \/ /\ NativeUnloadCanFail
               /\ zombie' = zombie \cup {k}
               /\ MarkStale(k)
               /\ Restore(k)
               /\ UNCHANGED live
    /\ UNCHANGED <<tickets, reserved, items, active, pc, key, victim, lastErr,
                   leader, shut, spc>>

\* The eviction callback: releaseTicket, one section under ticketsMu.  The
\* reservation, the item count, the ticket and the key's eviction error go
\* together, and then the ticket's done channel is closed.
EvictRelease(k) ==
    /\ evState[k] = "unloaded"
    /\ IF k \in tickets
       THEN /\ tickets' = tickets \ {k}
            /\ reserved' = reserved \ {k}
            /\ items' = items - 1
            /\ evErr' = [evErr EXCEPT ![k] = FALSE]
            /\ CloseTicket(k, "released")
       ELSE UNCHANGED <<tickets, reserved, items, evErr, watch>>
    /\ evState' = [evState EXCEPT ![k] = "none"]
    /\ UNCHANGED <<cache, live, zombie, active, pc, key, victim,
                   stale, lastErr, leader, shut, spc>>

-----------------------------------------------------------------------------
RemoveAll ==
    /\ cache' = {}
    /\ evState' = [k \in Keys |-> IF k \in cache THEN "queued" ELSE evState[k]]

\* Shutdown: set the flag, cancel loads, clear the eviction errors,
\* InvalidateAll.
ShutdownBegin ==
    /\ spc = "run"
    /\ shut' = TRUE
    /\ evErr' = [k \in Keys |-> FALSE]
    /\ RemoveAll
    /\ spc' = "loads"
    /\ UNCHANGED <<live, zombie, tickets, reserved, items, active, pc, key,
                   victim, watch, stale, lastErr, leader>>

\* Shutdown: loads.Wait returned, InvalidateAll again.
ShutdownLoadsDone ==
    /\ spc = "loads"
    /\ InFlight = {}
    /\ RemoveAll
    /\ spc' = "items"
    /\ UNCHANGED <<live, zombie, tickets, reserved, items, active, evErr, pc,
                   key, victim, watch, stale, lastErr, leader, shut>>

\* Shutdown: the final loop over itemsInPool.
ShutdownDrain ==
    /\ spc = "items"
    /\ \/ items <= 0 /\ spc' = "ok"
       \/ items > 0 /\ (\E k \in Keys : evErr[k]) /\ spc' = "err"
    /\ UNCHANGED <<poolVars, active, pc, key, victim, watch, stale, lastErr, leader, shut>>

-----------------------------------------------------------------------------
ClientStep(c) ==
    \/ Join(c) \/ Begin(c) \/ Snapshot(c) \/ Look(c) \/ PreWait(c) \/ Reserve(c)
    \/ EvictInvalidate(c) \/ EvictWait(c) \/ Load(c) \/ Store(c) \/ Reject(c)
    \/ Admit(c) \/ Release(c)

CallbackStep(k) == EvictRun(k) \/ EvictRelease(k)

ShutdownStep == ShutdownLoadsDone \/ ShutdownDrain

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
        /\ pc[c] = "evwait" /\ watch[c] = "open"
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
    \A c \in Clients : pc[c] = "using" => live[key[c]] > 0 /\ key[c] \notin zombie

\* 20.5.2: "publish only a fully initialized, validated handle."
CacheHoldsLiveHandles == \A k \in cache : live[k] > 0 /\ evState[k] = "none"

\* Config.MaxItems bounds the handles that exist at once.
CapRespected == Cardinality({k \in Keys : live[k] > 0}) <= MaxItems

\* A lookup never returns a handle that can no longer serve a request.
NoZombieInCache == cache \cap zombie = {}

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
EvictWaitEnds == \A c \in Clients : pc[c] = "evwait" ~> pc[c] # "evwait"
UnloadWaitEnds == \A c \in Clients : pc[c] = "prewait" ~> pc[c] # "prewait"

\* Every request that entered Acquire gets an answer.
\*
\* This does not hold in the model.  With a tight cap or budget, a caller
\* loading one key can be kept out forever by callers that keep reloading
\* another: each reload refills the pool just before the next attempt.  The
\* code ends this with an error after 64 attempts (maxAttempts), which the
\* model leaves out.  PoolEngineKnown.cfg lists it.
AcquireReturns ==
    \A c \in Clients : pc[c] \in {"sf", "wait", "begin", "snap", "look", "prewait",
                                  "reserve", "evinv", "evwait", "loading", "store",
                                  "reject"}
                       ~> pc[c] \in {"idle", "have"}

\* Once Shutdown starts it finishes.
ShutdownEnds == spc = "loads" ~> spc \in {"ok", "err"}
=============================================================================
