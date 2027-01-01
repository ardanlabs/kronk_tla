---------------------------- MODULE Lifecycle ----------------------------
(***************************************************************************)
(* A model of a model's whole life across three layers, from the pool      *)
(* down to the native context, at a coarser grain than the specs of each   *)
(* layer (pool, admission, batch).  Those specs model their                *)
(* neighbours as simple stand-ins; this one joins the real steps:          *)
(*                                                                         *)
(*   sdk/pool/engine      Pool.Acquire, the shared load (beginLoad,        *)
(*                        unloadRejected, reserveWithEviction,             *)
(*                        evictOneIdle, loader Load                        *)
(*                        and Validate, storeLoaded), Pool.Invalidate and  *)
(*                        idle expiry, Pool.Shutdown, the eviction         *)
(*                        callback (eviction, restoreAfterFailedEviction), *)
(*                        resman.Reserve and Release.                      *)
(*   sdk/kronk/pool       Pool.AquireModel passes Acquire through; the     *)
(*                        handle it returns is not a lease.  The engine's  *)
(*                        callback gives UnloadIfIdle five seconds. On a   *)
(*                        validation failure Unload adds its own deadline. *)
(*   sdk/kronk            Ready, UnloadIfIdle, Unload, acquireAdmission,   *)
(*                        releaseAdmission, nonStreaming, startStream (the *)
(*                        forwarding goroutine).                           *)
(*   sdk/kronk/model      Model.chatStreaming (Model.activeStreams), the   *)
(*                        end of a model stream (finishSlot, failJob,      *)
(*                        drainSlots), Model.Unload with batchEngine.stop. *)
(*                                                                         *)
(* Actors: clients that Acquire a key and then run one request (sync or    *)
(* stream) on the handle; one shared-load goroutine per key; one eviction  *)
(* callback per handle (otter runs OnDeletion on a new goroutine); and     *)
(* Shutdown.  Invalidate and idle expiry, cancellation and the timers are  *)
(* environment actions; a timer that can fire is enabled by a named        *)
(* CONSTANT.                                                               *)
(*                                                                         *)
(* Each action is one step that no other goroutine can split.  These are   *)
(* coarser than the Go code; each merged step's intermediate state is      *)
(* seen only by the goroutine that runs it, except where noted:            *)
(*   - LoadRun: loader.Load, Validate (and the Unload of a rejected        *)
(*     handle) and storeLoaded. The handle is unpublished until stored.    *)
(*     LoadReserve claims a pending slot before reserving; publication     *)
(*     converts it into an item. A rejected handle is never published.     *)
(*   - Rejected cleanup: only this key's flight or Shutdown after loads    *)
(*     drain can access it. Merge Unload and release on success.           *)
(*   - LFinish delivers the notification to all waiters. AcquireResult     *)
(*     reads the current cache entry separately, even for a lone waiter.   *)
(*   - Cache reads and Ready probes coincide. LoadLook also takes the      *)
(*     ticket and starts retiring a closed, idle entry in this step. Only  *)
(*     this flight can replace it. Its busy flag only delays a retry by    *)
(*     one recheck tick and is left out. The pool specs split out TTL and  *)
(*     late joins.                                                         *)
(*   - EvictIdle: the choice of a victim and Pool.invalidate.  pool        *)
(*     models them as two steps.                                           *)
(*   - UnloadIfIdle: check active use and close admission under shutdown.  *)
(*     drain.Wait then sees zero. Only the pool calls Unload here; direct  *)
(*     Unload of an active handle is covered by admission.                 *)
(*   - UnloadFree: batchEngine.stop returns, the wait for                  *)
(*     Model.activeStreams ends and the native context is freed once.      *)
(*     The generation model has no sequence/decision cleanup errors and    *)
(*     loadAdapters only retains nonzero handles (the pinned yzma          *)
(*     AdapterLoraFree rejects only zero).                                 *)
(*   - Release of a permit and of Kronk.activeStreams is one step          *)
(*     (admission splits them); so is the forwarding goroutine's           *)
(*     release and close.                                                  *)
(*   - EvictRelease: releaseTicket is one mutex section in the code too:   *)
(*     the reservation, itemsInPool, the ticket and the eviction error     *)
(*     change together and the ticket's done channel is closed.  So is     *)
(*     Restore (restoreAfterFailedEviction).                               *)
(*                                                                         *)
(* A handle is "live" (modelReady), "marked" (modelUnloading), "failed"    *)
(* (modelUnloadFailed) or "freed" (modelUnloaded). A failed stop leaves    *)
(* a native context and possibly a draining engine. A retry waits for      *)
(* that loop to exit; it never starts another engine. A model stream       *)
(* that the engine ends while stopped and not cancelled may lose its       *)
(* terminal response (TerminalBeforeCloseOnStop, BatchEngineKnown.cfg);    *)
(* this spec lets that happen and checks whether a client can see it.      *)
(*                                                                         *)
(* Left out on purpose: tokens, slots, queues and IMC (batch and           *)
(* imc cover them); logging, forwarding panics and a consumer that stops   *)
(* reading without cancelling (see admission); GPU devices and sizes       *)
(* (every model costs 1 of Budget);                                        *)
(* the eviction policy's preference (any idle entry may be chosen);        *)
(* InvalidateSync called from outside the pool engine; cache overflow and  *)
(* CauseReplacement events (the cache                                      *)
(* never holds more than Budget = MaxItems entries here, and               *)
(* RestoreFindsSlotFree checks that a restore never replaces an entry);    *)
(* overlapping Shutdown calls (retries after the cleanup worker exits      *)
(* are allowed); speech, decision and sequence-batch engines; and direct   *)
(* callers of Model that bypass Kronk. Handles are numbered 1..MaxLoads;   *)
(* a load beyond that fails as loader.Load can.                            *)
(*                                                                         *)
(* Run:  the command is at the top of Lifecycle.cfg and LifecycleLive.cfg  *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS
    \* @type: Set(Str);
    Keys,             \* model keys
    \* @type: Set(Str);
    Clients,          \* callers of Acquire that then run one request
    \* @type: Str;
    NoKey,
    \* @type: Int;
    MaxItems,         \* Config.MaxItems
    \* @type: Int;
    Budget,           \* the resource manager's budget; every model costs 1
    \* @type: Int;
    Capacity,         \* cap(krn.admissionCh)
    \* @type: Int;
    MaxLoads,         \* native handles created in one behaviour
    \* @type: Int;
    MaxAttempts,      \* maxAttempts in reserveWithEviction (64 in the code)
    \* @type: Bool;
    UnloadDeadline,   \* TRUE: Unload can time out, including rejected cleanup and retries
    \* @type: Bool;
    ValidateCanFail,  \* TRUE: Validate can reject a loaded handle
    \* @type: Bool;
    Timeouts,         \* TRUE: admission, ticket, TTL recheck and Shutdown timers can fire
    \* @type: Bool;
    CanCancel,        \* TRUE: the request context can end before or after admission
    \* @type: Bool;
    AcquireCanCancel  \* TRUE: a caller's context can end while it waits for a shared load

ASSUME /\ MaxItems \in Nat \ {0}
       /\ Budget \in Nat \ {0}
       /\ Capacity \in Nat \ {0}
       /\ MaxLoads \in Nat \ {0}
       /\ MaxAttempts \in Nat \ {0}
       /\ UnloadDeadline \in BOOLEAN
       /\ ValidateCanFail \in BOOLEAN
       /\ Timeouts \in BOOLEAN
       /\ CanCancel \in BOOLEAN
       /\ AcquireCanCancel \in BOOLEAN
       /\ NoKey \notin Keys

Handles == 1..MaxLoads
NoH == 0

VARIABLES
    \* The pool engine.
    \* @type: Str -> Int;
    cache,      \* cache[k]: the handle the cache returns for k, or NoH
    \* @type: Set(Str);
    reserved,   \* keys with a resman reservation
    \* @type: Set(Str);
    tickets,    \* keys in Pool.tickets
    \* @type: Int;
    items,      \* Pool.itemsInPool
    \* @type: Str -> Str;
    evErr,      \* Pool.evictionErrs: absent, ErrModelInUse or unload failure
    \* @type: Bool;
    shut,       \* Pool.shuttingDown
    \* @type: Str;
    spc,        \* where Shutdown is
    \* @type: Str -> Str;
    lpc,        \* lpc[k]: where the shared load of k is (singleflight)
    \* @type: Str -> Str;
    victim,     \* victim[k]: the entry the load of k waits to see evicted
    \* @type: Str -> Int;
    tries,      \* tries[k]: evictions the load of k has waited for
    \* @type: Str -> Str;
    lwatch,     \* lwatch[k]: the poolTicket the load of k waits on.  "none";
                \* "open": its done channel is open; "released": closed by
                \* releaseTicket; "busy" or "failed": closed with
                \* ErrModelInUse or an unload error by
                \* restoreAfterFailedEviction
    \* @type: Str -> Int;
    rejected,   \* Pool.rejected: unpublished handle still awaiting cleanup
    \* @type: Int;
    nextH,      \* the number the next loaded handle gets
    \* One handle (Kronk, Model and its batch engine).
    \* @type: Int -> Str;
    hkey,       \* hkey[h]: the key h was loaded for
    \* @type: Int -> Str;
    hst,        \* hst[h]: "none", "live", "marked", "failed" or "freed"
    \* @type: Int -> Str;
    evc,        \* evc[h]: where the eviction callback for h is
    \* One client.
    \* @type: Str -> Str;
    pc,         \* pc[c]: where client c is
    \* @type: Str -> Str;
    key,        \* key[c]: the key c asked for
    \* @type: Str -> Int;
    hh,         \* hh[c]: the handle c holds
    \* @type: Str -> Str;
    shape,      \* shape[c]: "sync" or "stream"
    \* @type: Str -> Bool;
    cancelled,  \* cancelled[c]: c's context is done
    \* @type: Str -> Bool;
    mstream,    \* mstream[c]: the model runs a stream for c (Model.activeStreams)
    \* @type: Str -> Bool;
    mterm,      \* mterm[c]: the model's stream for c ended with a terminal response
    \* History, for the rules.
    \* @type: Bool;
    silent,     \* a stream that was not cancelled closed without a terminal response
    \* @type: Bool;
    dup,        \* a shared load failed with resman.ErrDuplicateKey
    \* @type: Bool;
    badHit      \* Acquire selected a handle that was not ready

poolVars   == <<cache, reserved, tickets, items, evErr, shut, spc>>
loadVars   == <<lpc, victim, tries, lwatch, rejected, nextH>>
\* @type: <<Int -> Str, Int -> Str, Int -> Str>>;
handleVars == <<hkey, hst, evc>>
clientVars == <<pc, key, hh, shape, cancelled, mstream, mterm>>
\* @type: <<Bool, Bool, Bool>>;
histVars   == <<silent, dup, badHit>>

vars == <<poolVars, loadVars, handleVars, clientVars, histVars>>

\* Requests counted in Kronk.activeStreams of h: between acquireAdmission's
\* Add(1) and releaseAdmission's Add(-1).
Counted(h) == {c \in Clients : hh[c] = h /\ pc[c] \in {"wait", "check", "run", "stream", "drain"}}
\* Requests that hold one of h's admission permits.
Holders(h) == {c \in Clients : hh[c] = h /\ pc[c] \in {"check", "run", "stream", "drain"}}
\* Streams counted in Model.activeStreams of h.
MStreams(h) == {c \in Clients : mstream[c] /\ hh[c] = h}
\* The native model of h exists.
Alive(h) == hst[h] \in {"live", "marked", "failed"}
\* handleReady calls Kronk.Ready. Raw GetExisting does not. Kronk.Ready
\* also asks Model.Ready under the same lock. For a generation model that
\* is false only once Model.Unload has started, and Kronk leaves modelReady
\* before it calls Model.Unload, so the handle state decides.
Ready(k) == cache[k] # NoH /\ hst[cache[k]] = "live"
\* Code that uses the native context may run for c: a synchronous call, the
\* preparation of a stream, or the batch engine running c's stream.
NativeWork(c) == pc[c] = "run" \/ mstream[c]
\* Shared loads that are inside beginLoad's WaitGroup (Pool.loads).
InFlight == {k \in Keys : lpc[k] \notin {"none", "begin"}}
\* Pool.pendingLoads: a slot is retained across budget evictions, but a
\* load evicting to get under the item cap has no slot yet.
Pending == {k \in Keys : lpc[k] \in {"budget", "budgetwait", "load"} \/ rejected[k] # NoH}

TypeOK ==
    /\ cache \in [Keys -> Handles \cup {NoH}]
    /\ reserved \subseteq Keys
    /\ tickets \subseteq Keys
    /\ items \in Int
    /\ evErr \in [Keys -> {"none", "busy", "failed"}]
    /\ shut \in BOOLEAN
    /\ spc \in {"run", "loads", "detached", "items", "ok", "err"}
    /\ lpc \in [Keys -> {"none", "begin", "retry", "look", "prewait", "retire", "reserve",
                         "evwait", "budget", "budgetwait", "load"}]
    /\ rejected \in [Keys -> Handles \cup {NoH}]
    /\ victim \in [Keys -> Keys]
    /\ tries \in [Keys -> 0..MaxAttempts]
    /\ lwatch \in [Keys -> {"none", "open", "released", "busy", "failed"}]
    /\ nextH \in 1..(MaxLoads + 1)
    /\ hkey \in [Handles -> Keys \cup {NoKey}]
    /\ hst \in [Handles -> {"none", "live", "marked", "failed", "freed"}]
    /\ evc \in [Handles -> {"none", "queued", "unload", "model", "release"}]
    /\ pc \in [Clients -> {"idle", "sf", "result", "sf2", "result2", "have",
                           "wait", "check", "run", "stream", "drain"}]
    /\ key \in [Clients -> Keys \cup {NoKey}]
    /\ hh \in [Clients -> Handles \cup {NoH}]
    /\ shape \in [Clients -> {"sync", "stream"}]
    /\ cancelled \in [Clients -> BOOLEAN]
    /\ mstream \in [Clients -> BOOLEAN]
    /\ mterm \in [Clients -> BOOLEAN]
    /\ silent \in BOOLEAN
    /\ dup \in BOOLEAN
    /\ badHit \in BOOLEAN

Init ==
    /\ cache = [k \in Keys |-> NoH]
    /\ reserved = {}
    /\ tickets = {}
    /\ items = 0
    /\ evErr = [k \in Keys |-> "none"]
    /\ shut = FALSE
    /\ spc = "run"
    /\ lpc = [k \in Keys |-> "none"]
    /\ victim = [k \in Keys |-> k]
    /\ tries = [k \in Keys |-> 0]
    /\ lwatch = [k \in Keys |-> "none"]
    /\ rejected = [k \in Keys |-> NoH]
    /\ nextH = 1
    /\ hkey = [h \in Handles |-> NoKey]
    /\ hst = [h \in Handles |-> "none"]
    /\ evc = [h \in Handles |-> "none"]
    /\ pc = [c \in Clients |-> "idle"]
    /\ key = [c \in Clients |-> NoKey]
    /\ hh = [c \in Clients |-> NoH]
    /\ shape = [c \in Clients |-> "sync"]
    /\ cancelled = [c \in Clients |-> FALSE]
    /\ mstream = [c \in Clients |-> FALSE]
    /\ mterm = [c \in Clients |-> FALSE]
    /\ silent = FALSE
    /\ dup = FALSE
    /\ badHit = FALSE

-----------------------------------------------------------------------------
(* Building blocks.  None of these is an action on its own.                *)

\* Reset the caller. Keep the identity of any outstanding native work so
\* the safety checks can detect premature release, even after cancellation.
Return(c) ==
    /\ pc' = [pc EXCEPT ![c] = "idle"]
    /\ key' = [key EXCEPT ![c] = NoKey]
    /\ hh' = [hh EXCEPT ![c] = IF mstream[c] THEN @ ELSE NoH]
    /\ cancelled' = [cancelled EXCEPT ![c] = mstream[c] /\ @]
    /\ shape' = [shape EXCEPT ![c] = "sync"]
    /\ mterm' = [mterm EXCEPT ![c] = FALSE]

\* The shared load of k returns h (NoH for an error).  The singleflight
\* delivers the same result to every caller still waiting for it.
LFinish(k, h) ==
    LET W == {c \in Clients : pc[c] \in {"sf", "sf2"} /\ key[c] = k}
    IN  /\ pc' = [c \in Clients |-> IF c \notin W THEN pc[c]
                                    ELSE IF h = NoH THEN "idle"
                                    ELSE IF pc[c] = "sf" THEN "result" ELSE "result2"]
        /\ UNCHANGED hh
        /\ key' = [c \in Clients |-> IF c \in W /\ h = NoH THEN NoKey ELSE key[c]]
        /\ cancelled' = [c \in Clients |-> IF c \in W /\ h = NoH THEN FALSE ELSE cancelled[c]]
        /\ lpc' = [lpc EXCEPT ![k] = "none"]
        /\ victim' = [victim EXCEPT ![k] = k]
        /\ tries' = [tries EXCEPT ![k] = 0]
        /\ lwatch' = [lwatch EXCEPT ![k] = "none"]

\* cache.Invalidate(k): the entry leaves the cache and otter starts the
\* deletion callback on a new goroutine.
Remove(k) ==
    /\ cache' = [cache EXCEPT ![k] = NoH]
    /\ evc' = [evc EXCEPT ![cache[k]] = "queued"]

\* cache.InvalidateAll.
RemoveAll ==
    /\ cache' = [k \in Keys |-> NoH]
    /\ evc' = [h \in Handles |->
                 IF \E k \in Keys : cache[k] = h THEN "queued" ELSE evc[h]]

\* Shared loads that wait on the done channel of kk's current ticket: the
\* load of kk itself, or a load that evicts kk.
Watchers(kk) ==
    {k \in Keys : /\ lwatch[k] = "open"
                  /\ \/ lpc[k] \in {"prewait", "retire"} /\ k = kk
                     \/ lpc[k] \in {"evwait", "budgetwait"} /\ victim[k] = kk}

\* close(t.done) on kk's current ticket.
CloseTicket(kk, how) ==
    lwatch' = [k \in Keys |-> IF k \in Watchers(kk) THEN how ELSE lwatch[k]]

\* restoreAfterFailedEviction, one section under ticketsMu: cache.Set, the
\* eviction error, and the old ticket closed with the error while a new one
\* takes its place.  The item count and the reservation stay.
Restore(h, err) ==
    /\ cache' = [cache EXCEPT ![hkey[h]] = h]
    /\ evErr' = [evErr EXCEPT ![hkey[h]] = err]
    /\ evc' = [evc EXCEPT ![h] = "none"]
    /\ IF hkey[h] \in tickets THEN CloseTicket(hkey[h], err) ELSE UNCHANGED lwatch

-----------------------------------------------------------------------------
(* A client: Acquire, then one request on the handle it got.               *)

\* Observe readiness at selection, not later: an acquired handle is not a lease.
Hit(c, k) ==
    /\ pc' = [pc EXCEPT ![c] = "have"]
    /\ hh' = [hh EXCEPT ![c] = cache[k]]
    /\ badHit' = (badHit \/ hst[cache[k]] # "live" \/ cancelled[c])
    /\ UNCHANGED lpc

Join(c, k, attempt) ==
    /\ pc' = [pc EXCEPT ![c] = attempt]
    /\ lpc' = [lpc EXCEPT ![k] = IF @ = "none" THEN "begin" ELSE @]
    /\ UNCHANGED <<hh, badHit>>

\* Pool.Acquire: refuse after shutdown, else look the key up.  A miss joins
\* the shared load of the key, starting it if none runs (loadGroup.DoChan).
AcquireStart(c, k) ==
    /\ pc[c] = "idle"
    /\ ~mstream[c]
    /\ ~shut
    /\ key' = [key EXCEPT ![c] = k]
    /\ IF Ready(k) THEN Hit(c, k) ELSE Join(c, k, "sf")
    /\ UNCHANGED <<poolVars, victim, tries, lwatch, rejected, nextH, handleVars, shape,
                   cancelled, mstream, mterm, silent, dup>>

\* A successful flight wakes each waiter. Even a lone waiter checks the
\* current entry and its own context, retrying a lost entry just once.
AcquireResult(c) ==
    LET k == key[c]
    IN  /\ pc[c] \in {"result", "result2"}
        /\ IF shut \/ cancelled[c] \/ (~Ready(k) /\ pc[c] = "result2")
           THEN Return(c) /\ UNCHANGED <<lpc, badHit>>
           ELSE /\ IF Ready(k) THEN Hit(c, k) ELSE Join(c, k, "sf2")
                /\ UNCHANGED <<key, cancelled, shape, mterm>>
        /\ UNCHANGED <<poolVars, victim, tries, lwatch, rejected, nextH, handleVars,
                       mstream, silent, dup>>

\* Pool.Acquire: the select sees ctx.Done().  The shared load goes on.
AcquireGiveUp(c) ==
    /\ pc[c] \in {"sf", "sf2"}
    /\ cancelled[c]
    /\ Return(c)
    /\ UNCHANGED <<poolVars, loadVars, handleVars, mstream, histVars>>

\* acquireAdmission counts a request under the same lock as UnloadIfIdle.
Enter(c, s) ==
    LET h == hh[c]
    IN  /\ pc[c] = "have"
        /\ IF hst[h] # "live"
           THEN Return(c)                 \* ErrModelUnavailable
           ELSE /\ pc' = [pc EXCEPT ![c] = "wait"]
                /\ shape' = [shape EXCEPT ![c] = s]
                /\ UNCHANGED <<key, hh, cancelled, mterm>>
        /\ UNCHANGED <<poolVars, loadVars, handleVars, mstream, histVars>>

\* acquireAdmission, the select: krn.admissionCh <- struct{}{}.
Admit(c) ==
    /\ pc[c] = "wait"
    /\ Cardinality(Holders(hh[c])) < Capacity
    /\ pc' = [pc EXCEPT ![c] = "check"]
    /\ UNCHANGED <<poolVars, loadVars, handleVars, key, hh, shape, cancelled,
                   mstream, mterm, histVars>>

\* The send can win even when Done is ready. Recheck before starting work.
\* Merge successful beginActiveOperation with entry into the model: the
\* counted request excludes UnloadIfIdle throughout both unloaded checks.
StartWork(c) ==
    /\ pc[c] = "check"
    /\ ~cancelled[c]
    /\ pc' = [pc EXCEPT ![c] = "run"]
    /\ UNCHANGED <<poolVars, loadVars, handleVars, key, hh, shape, cancelled,
                   mstream, mterm, histVars>>

\* Cancellation or timeout before or after the send returns any permit
\* and decrements activeStreams without starting the model.
WaitCancel(c) ==
    /\ pc[c] \in {"wait", "check"}
    /\ cancelled[c]
    /\ Return(c)
    /\ UNCHANGED <<poolVars, loadVars, handleVars, mstream, histVars>>

WaitTimeout(c) ==
    /\ Timeouts
    /\ pc[c] \in {"wait", "check"}
    /\ Return(c)
    /\ UNCHANGED <<poolVars, loadVars, handleVars, mstream, histVars>>

\* nonStreaming: f(mdl) returns (Model.Chat collects until the model closes
\* its stream, also when the context ends), then the deferred
\* releaseAdmission.
SyncDone(c) ==
    /\ pc[c] = "run"
    /\ shape[c] = "sync"
    /\ Return(c)
    /\ UNCHANGED <<poolVars, loadVars, handleVars, mstream, histVars>>

\* No channel on preparation error or panic: chatStreaming ends the active
\* operation and startStream's startup defer gives back the permit.
StartFail(c) ==
    /\ pc[c] = "run"
    /\ shape[c] = "stream"
    /\ Return(c)
    /\ UNCHANGED <<poolVars, loadVars, handleVars, mstream, histVars>>

\* Hand off the active operation to the batch engine, and the permit to
\* startStream's forwarding goroutine.
StreamStart(c) ==
    /\ pc[c] = "run"
    /\ shape[c] = "stream"
    /\ pc' = [pc EXCEPT ![c] = "stream"]
    /\ mstream' = [mstream EXCEPT ![c] = TRUE]
    /\ UNCHANGED <<poolVars, loadVars, handleVars, key, hh, shape, cancelled,
                   mterm, histVars>>

\* The batch engine ends c's stream: finishSlot or failJob lowers
\* Model.activeStreams and closes the stream.  It happens when generation
\* ends, when the loop sees the context done, or in drainSlots.  A stream
\* that is not cancelled gets a terminal response, except possibly when the
\* engine is stopping (BatchEngineKnown.cfg, TerminalBeforeCloseOnStop).
ModelFinish(c) ==
    /\ mstream[c]
    /\ mstream' = [mstream EXCEPT ![c] = FALSE]
    /\ \E t \in BOOLEAN :
          /\ ~t => cancelled[c] \/ hst[hh[c]] # "live"
          /\ mterm' = [mterm EXCEPT ![c] = t]
    /\ UNCHANGED <<poolVars, loadVars, handleVars, pc, key, hh, cancelled, shape, histVars>>

\* The forwarding goroutine: range over the model's stream ends; the
\* deferred releaseAdmission, then close(ch).  The caller has seen a
\* terminal response if the model sent one.
ForwardDone(c) ==
    /\ pc[c] \in {"stream", "drain"}
    /\ ~mstream[c]
    /\ silent' = (silent \/ (~mterm[c] /\ ~cancelled[c]))
    /\ Return(c)
    /\ UNCHANGED <<poolVars, loadVars, handleVars, mstream, dup, badHit>>

\* sendMessage returns ctx.Err(). Drain source before attempting the bounded
\* error send, releasing admission and exposing EOF (ForwardDone).
ForwardCancel(c) ==
    /\ pc[c] = "stream"
    /\ cancelled[c]
    /\ pc' = [pc EXCEPT ![c] = "drain"]
    /\ UNCHANGED <<poolVars, loadVars, handleVars, key, hh, shape, cancelled,
                   mstream, mterm, histVars>>

\* Cancellation after the admission recheck does not undo admission.
Cancel(c) ==
    /\ ~cancelled[c]
    /\ \/ CanCancel /\ pc[c] \in {"have", "wait", "check", "run", "stream"}
       \/ AcquireCanCancel /\ pc[c] \in {"sf", "result", "sf2", "result2"}
    /\ cancelled' = [cancelled EXCEPT ![c] = TRUE]
    /\ UNCHANGED <<poolVars, loadVars, handleVars, pc, key, hh, shape, mstream,
                   mterm, histVars>>

-----------------------------------------------------------------------------
(* The shared load of key k (the function given to loadGroup.DoChan).      *)

\* beginLoad.
LoadBegin(k) ==
    /\ lpc[k] = "begin"
    /\ IF shut THEN LFinish(k, NoH)
       ELSE /\ lpc' = [lpc EXCEPT ![k] = IF rejected[k] = NoH THEN "look" ELSE "retry"]
            /\ UNCHANGED <<pc, hh, key, cancelled, victim, tries, lwatch>>
    /\ UNCHANGED <<poolVars, rejected, nextH, handleVars, shape, mstream, mterm, histVars>>

\* unloadRejected succeeded. Only now drop the reservation and pending slot.
CleanRejected(k) ==
    /\ rejected[k] # NoH
    /\ hst' = [hst EXCEPT ![rejected[k]] = "freed"]
    /\ rejected' = [rejected EXCEPT ![k] = NoH]
    /\ reserved' = reserved \ {k}

\* A new shared load retries cleanup before it can look up or reserve k.
\* Another failure ends this flight, retaining the same handle and slot.
LoadRetry(k) ==
    /\ lpc[k] = "retry"
    /\ \/ /\ CleanRejected(k)
          /\ lpc' = [lpc EXCEPT ![k] = "look"]
          /\ UNCHANGED <<pc, hh, key, cancelled, victim, tries, lwatch>>
       \/ /\ UnloadDeadline
          /\ LFinish(k, NoH)
          /\ UNCHANGED <<hst, rejected, reserved>>
    /\ UNCHANGED <<cache, tickets, items, evErr, shut, spc, nextH, hkey, evc,
                   shape, mstream, mterm, histVars>>

\* A miss with a ticket waits for the callback. A restored but closed handle
\* is retired by this key's flight, never by an individual waiter, and only
\* when no request is counted on it (Pool.invalidate). Otherwise the flight
\* waits on the ticket and the recheck timer until its calls have drained.
LoadLook(k) ==
    /\ lpc[k] = "look"
    /\ IF Ready(k) THEN LFinish(k, cache[k]) /\ UNCHANGED <<cache, evc, evErr>>
       ELSE IF cache[k] # NoH /\ Counted(cache[k]) = {}
       THEN /\ Remove(k)
            /\ evErr' = [evErr EXCEPT ![k] = "none"]
            /\ lpc' = [lpc EXCEPT ![k] = "retire"]
            /\ lwatch' = [lwatch EXCEPT ![k] = "open"]
            /\ UNCHANGED <<pc, hh, key, cancelled, victim, tries>>
       ELSE /\ lpc' = [lpc EXCEPT ![k] = IF k \in tickets THEN "prewait" ELSE "reserve"]
            /\ lwatch' = [lwatch EXCEPT ![k] = IF k \in tickets THEN "open" ELSE "none"]
            /\ UNCHANGED <<pc, hh, key, cancelled, victim, tries, cache, evc, evErr>>
    /\ UNCHANGED <<reserved, tickets, items, shut, spc, rejected, nextH, hkey, hst,
                   shape, mstream, mterm, histVars>>

\* A recheck tick can wake this loop even when the ticket is open: a
\* positive TTL arms it, and so does a closed entry that is still cached.
\* The pool's cancellation wins after either wakeup.
LoadUnloadWait(k) ==
    /\ lpc[k] = "prewait"
    /\ IF shut THEN LFinish(k, NoH)
       ELSE /\ lwatch[k] # "open" \/ Timeouts \/ cache[k] # NoH
            /\ lpc' = [lpc EXCEPT ![k] = "look"]
            /\ lwatch' = [lwatch EXCEPT ![k] = "none"]
            /\ UNCHANGED <<pc, hh, key, cancelled, victim, tries>>
    /\ UNCHANGED <<poolVars, rejected, nextH, handleVars, shape, mstream, mterm, histVars>>

\* The flight waits on the ticket of the entry it retires, then loops. A
\* release leaves LoadLook nothing to find, so it reserves without using a
\* victim attempt. ErrModelInUse sends the flight back to wait for the
\* calls. Any other unload error ends it, and so does the pool closing.
LoadRetire(k) ==
    /\ lpc[k] = "retire"
    /\ \/ /\ lwatch[k] \in {"released", "busy"} /\ ~shut
          /\ lpc' = [lpc EXCEPT ![k] = "look"]
          /\ lwatch' = [lwatch EXCEPT ![k] = "none"]
          /\ UNCHANGED <<pc, hh, key, cancelled, victim, tries>>
       \/ (shut \/ lwatch[k] = "failed") /\ LFinish(k, NoH)
    /\ UNCHANGED <<poolVars, rejected, nextH, handleVars, shape, mstream, mterm, histVars>>

\* evictOneIdle through Pool.invalidate, called by InvalidateSync: an idle
\* entry is one whose Kronk.ActiveStreams is zero.  The entry leaves the
\* cache, its eviction error is cleared and the load takes its ticket.
EvictIdle(k, wait) ==
    LET idle == {v \in Keys \ {k} : cache[v] # NoH /\ Counted(cache[v]) = {}}
    IN  IF idle = {}
        THEN LFinish(k, NoH) /\ UNCHANGED <<cache, evErr, evc>>   \* ErrServerBusy
        ELSE \E v \in idle :
               /\ evErr' = [evErr EXCEPT ![v] = "none"]
               /\ Remove(v)
               /\ victim' = [victim EXCEPT ![k] = v]
               /\ lpc' = [lpc EXCEPT ![k] = wait]
               /\ lwatch' = [lwatch EXCEPT ![k] = IF v \in tickets THEN "open" ELSE "released"]
               /\ UNCHANGED <<pc, hh, key, cancelled, tries>>

\* One pass of reserveWithEviction. Merge tryReserveSlot and Reserve.
LoadReserve(k) ==
    /\ lpc[k] \in {"reserve", "budget"}
    /\ IF lpc[k] = "reserve" /\ items + Cardinality(Pending) >= MaxItems
       THEN EvictIdle(k, "evwait") /\ UNCHANGED <<reserved, dup>>
       ELSE IF k \in reserved
       THEN /\ LFinish(k, NoH)
            /\ dup' = TRUE
            /\ UNCHANGED <<cache, evErr, evc, reserved>>
       ELSE IF Cardinality(reserved) < Budget
       THEN /\ reserved' = reserved \cup {k}
            /\ lpc' = [lpc EXCEPT ![k] = "load"]
            /\ UNCHANGED <<cache, evErr, evc, pc, hh, key, cancelled, victim,
                           tries, lwatch, dup>>
       ELSE EvictIdle(k, "budgetwait") /\ UNCHANGED <<reserved, dup>>
    /\ UNCHANGED <<tickets, items, shut, spc, rejected, nextH, hkey, hst, shape, mstream,
                   mterm, silent, badHit>>

\* The select in InvalidateSync, and the attempt count of
\* reserveWithEviction: the ticket's done channel, or the load context,
\* which Shutdown cancels.  Go picks either case when both are ready.
LoadEvictWait(k) ==
    /\ lpc[k] \in {"evwait", "budgetwait"}
    /\ \/ /\ lwatch[k] = "released"
          /\ IF tries[k] + 1 >= MaxAttempts
             THEN LFinish(k, NoH)                \* "gave up"
             ELSE /\ tries' = [tries EXCEPT ![k] = @ + 1]
                  /\ victim' = [victim EXCEPT ![k] = k]
                  /\ lpc' = [lpc EXCEPT ![k] = IF @ = "evwait" THEN "reserve" ELSE "budget"]
                  /\ lwatch' = [lwatch EXCEPT ![k] = "none"]
                  /\ UNCHANGED <<pc, hh, key, cancelled>>
       \/ lwatch[k] \in {"busy", "failed"} /\ LFinish(k, NoH)
       \/ shut /\ LFinish(k, NoH)                \* loadsCtx is cancelled
    /\ UNCHANGED <<poolVars, rejected, nextH, handleVars, shape, mstream, mterm, histVars>>

\* maxEvictionWait: either wait on a ticket runs out after 60 seconds. The
\* flight arms it once for its whole loop, retirement included.
LoadEvictTimeout(k) ==
    /\ Timeouts
    /\ lpc[k] \in {"prewait", "retire", "evwait", "budgetwait"}
    /\ LFinish(k, NoH)
    /\ UNCHANGED <<poolVars, rejected, nextH, handleVars, shape, mstream, mterm, histVars>>

\* loader.Load, Validate and storeLoaded (see the header).
\*   - Load fails: release the reservation.
\*   - Validate fails: record h in rejected and attempt cleanup immediately
\*     without load cancellation. A timeout leaves the native model, slot
\*     and reservation together. Neither outcome publishes a ticket.
\*   - storeLoaded: publish under lifecycleMu, or if Shutdown won the lock,
\*     leave the handle private in rejected and return ErrPoolClosed.
LoadRun(k) ==
    LET h == nextH
    IN  /\ lpc[k] = "load"
        /\ \/ /\ h > MaxLoads
              /\ reserved' = reserved \ {k}
              /\ LFinish(k, NoH)
              /\ UNCHANGED <<cache, tickets, items, rejected, nextH, hkey, hst, evc>>
           \/ /\ h <= MaxLoads
              /\ ValidateCanFail
              /\ nextH' = h + 1
              /\ hkey' = [hkey EXCEPT ![h] = k]
              /\ \/ /\ hst' = [hst EXCEPT ![h] = "freed"]
                    /\ reserved' = reserved \ {k}
                    /\ UNCHANGED rejected
                 \/ /\ UnloadDeadline
                    /\ hst' = [hst EXCEPT ![h] = "failed"]
                    /\ rejected' = [rejected EXCEPT ![k] = h]
                    /\ UNCHANGED reserved
              /\ LFinish(k, NoH)
              /\ UNCHANGED <<cache, tickets, items, evc>>
           \/ /\ h <= MaxLoads
              /\ nextH' = h + 1
              /\ hkey' = [hkey EXCEPT ![h] = k]
              /\ hst' = [hst EXCEPT ![h] = "live"]
              /\ IF shut
                 THEN /\ rejected' = [rejected EXCEPT ![k] = h]
                      /\ LFinish(k, NoH)
                      /\ UNCHANGED <<cache, tickets, items>>
                 ELSE /\ cache' = [cache EXCEPT ![k] = h]
                      /\ tickets' = tickets \cup {k}
                      /\ items' = items + 1
                      /\ LFinish(k, h)
                      /\ UNCHANGED rejected
              /\ UNCHANGED <<reserved, evc>>
        /\ UNCHANGED <<evErr, shut, spc, shape, mstream, mterm, histVars>>

-----------------------------------------------------------------------------
(* The eviction callback for handle h, with Kronk.UnloadIfIdle.            *)

\* eviction: read ActiveStreams; an active handle is restored with
\* ErrModelInUse.
EvictCheck(h) ==
    /\ evc[h] = "queued"
    /\ IF Counted(h) # {}
       THEN Restore(h, "busy")
       ELSE evc' = [evc EXCEPT ![h] = "unload"] /\ UNCHANGED <<cache, evErr, lwatch>>
    /\ UNCHANGED <<reserved, tickets, items, shut, spc, lpc, victim, tries, rejected, nextH, hkey, hst,
                   clientVars, histVars>>

\* An admission between EvictCheck and the lock makes UnloadIfIdle return
\* (false, nil) immediately. Otherwise mark under that lock and start or
\* resume Model.Unload. This callback is the only owner of the ticket.
UnloadIfIdle(h) ==
    /\ evc[h] = "unload"
    /\ IF Counted(h) # {}
       THEN Restore(h, "busy") /\ UNCHANGED hst
       ELSE /\ hst' = [hst EXCEPT ![h] = "marked"]
            /\ evc' = [evc EXCEPT ![h] = "model"]
            /\ UNCHANGED <<cache, evErr, lwatch>>
    /\ UNCHANGED <<reserved, tickets, items, shut, spc, lpc, victim, tries, rejected, nextH, hkey,
                   clientVars, histVars>>

\* Model.Unload: batchEngine.stop sees the loop exit (drainSlots ended every
\* stream of the engine), Model.activeStreams is zero, the native context is
\* freed.
UnloadFree(h) ==
    /\ evc[h] = "model"
    /\ MStreams(h) = {}
    /\ hst' = [hst EXCEPT ![h] = "freed"]
    /\ evc' = [evc EXCEPT ![h] = "release"]
    /\ UNCHANGED <<cache, reserved, tickets, items, evErr, shut, spc, loadVars, hkey,
                   clientVars, histVars>>

\* Model.Unload: the context ends in batchEngine.stop or in the wait for
\* Model.activeStreams. Model.unloaded remains true. Kronk enters
\* modelUnloadFailed; the callback restores it without reopening admission.
UnloadFail(h) ==
    /\ UnloadDeadline
    /\ evc[h] = "model"
    /\ hst' = [hst EXCEPT ![h] = "failed"]
    /\ Restore(h, "failed")
    /\ UNCHANGED <<reserved, tickets, items, shut, spc, lpc, victim, tries, rejected, nextH, hkey,
                   clientVars, histVars>>

\* eviction: releaseTicket, one section under ticketsMu.  The reservation,
\* the item count, the ticket and the key's eviction error go together, and
\* then the ticket's done channel is closed.
EvictRelease(h) ==
    LET k == hkey[h]
    IN  /\ evc[h] = "release"
        /\ IF k \in tickets
           THEN /\ tickets' = tickets \ {k}
                /\ reserved' = reserved \ {k}
                /\ items' = items - 1
                /\ evErr' = [evErr EXCEPT ![k] = "none"]
                /\ CloseTicket(k, "released")
           ELSE UNCHANGED <<tickets, reserved, items, evErr, lwatch>>
        /\ evc' = [evc EXCEPT ![h] = "none"]
        /\ UNCHANGED <<cache, shut, spc, lpc, victim, tries, rejected, nextH, hkey, hst,
                       clientVars, histVars>>

-----------------------------------------------------------------------------
(* The environment and Shutdown.                                           *)

\* Pool.Invalidate, and idle expiry (TTL), which removes an entry the same
\* way (without clearing the eviction error).
Invalidate(k) ==
    /\ cache[k] # NoH
    /\ \E clear \in BOOLEAN :
          evErr' = [evErr EXCEPT ![k] = IF clear THEN "none" ELSE @]
    /\ Remove(k)
    /\ UNCHANGED <<reserved, tickets, items, shut, spc, loadVars, hkey, hst,
                   clientVars, histVars>>

\* Shutdown: set the flag and cancel loads under lifecycleMu,
\* clearEvictionErrors, InvalidateAll.
ShutdownBegin ==
    /\ spc \in {"run", "err"}
    /\ shut' = TRUE
    /\ evErr' = [k \in Keys |-> "none"]
    /\ RemoveAll
    /\ spc' = "loads"
    /\ UNCHANGED <<reserved, tickets, items, loadVars, hkey, hst, clientVars,
                   histVars>>

\* The caller can give up, but the worker still waits for all loads and
\* owns rejected until it finishes. There is no second InvalidateAll.
ShutdownTimeout ==
    /\ Timeouts
    /\ spc \in {"loads", "items"}
    /\ spc' = IF spc = "loads" THEN "detached" ELSE "err"
    /\ UNCHANGED <<cache, reserved, tickets, items, evErr, shut, loadVars,
                   handleVars, clientVars, histVars>>

\* With loads drained, choose successful cleanups in any order. The worker
\* uses a separate deadline, even after the caller has stopped waiting.
ShutdownCleanup(k) ==
    /\ spc \in {"loads", "detached"}
    /\ InFlight = {}
    /\ CleanRejected(k)
    /\ UNCHANGED <<cache, tickets, items, evErr, shut, spc, lpc, victim, tries,
                   lwatch, nextH, hkey, evc, clientVars, histVars>>

\* Remaining cleanups failed or the worker's context expired before they
\* started. Either way, keep private handles, slots and reservations.
ShutdownLoadsDone ==
    /\ spc \in {"loads", "detached"}
    /\ InFlight = {}
    /\ IF \E k \in Keys : rejected[k] # NoH
       THEN /\ UnloadDeadline
            /\ spc' = "err"
            /\ \E attempted \in SUBSET Keys :
                  hst' = [h \in Handles |-> IF \E k \in attempted : rejected[k] = h
                                           THEN "failed" ELSE hst[h]]
       ELSE /\ spc' = IF spc = "detached" THEN "err" ELSE "items"
            /\ UNCHANGED hst
    /\ UNCHANGED <<cache, reserved, tickets, items, evErr, shut, loadVars,
                   hkey, evc, clientVars, histVars>>

\* retryIdleEvictions retries only ErrModelInUse once the entry is idle.
\* The callback checks again; a previously acquired client may still enter.
ShutdownRetry(k) ==
    /\ spc = "items"
    /\ items > 0
    /\ evErr[k] = "busy"
    /\ cache[k] # NoH /\ Counted(cache[k]) = {}
    /\ evErr' = [evErr EXCEPT ![k] = "none"]
    /\ Remove(k)
    /\ UNCHANGED <<reserved, tickets, items, shut, spc, loadVars, hkey, hst,
                   clientVars, histVars>>

ShutdownDrain ==
    /\ spc = "items"
    /\ \/ items <= 0 /\ spc' = "ok"
       \/ items > 0 /\ (\E k \in Keys : evErr[k] = "failed") /\ spc' = "err"
    /\ UNCHANGED <<cache, reserved, tickets, items, evErr, shut, loadVars,
                   handleVars, clientVars, histVars>>

-----------------------------------------------------------------------------
ClientStep(c) ==
    \/ \E s \in {"sync", "stream"} : Enter(c, s)
    \/ AcquireResult(c) \/ AcquireGiveUp(c)
    \/ Admit(c) \/ WaitCancel(c) \/ WaitTimeout(c) \/ StartWork(c) \/ SyncDone(c)
    \/ StartFail(c) \/ StreamStart(c) \/ ForwardDone(c) \/ ForwardCancel(c)

LoadStep(k) ==
    LoadBegin(k) \/ LoadRetry(k) \/ LoadLook(k) \/ LoadUnloadWait(k) \/ LoadReserve(k)
    \/ LoadRetire(k) \/ LoadEvictWait(k) \/ LoadEvictTimeout(k) \/ LoadRun(k)

CallbackStep(h) ==
    \/ EvictCheck(h) \/ UnloadIfIdle(h)
    \/ UnloadFree(h) \/ UnloadFail(h) \/ EvictRelease(h)

ShutdownStep ==
    \/ ShutdownLoadsDone \/ ShutdownDrain
    \/ \E k \in Keys : ShutdownCleanup(k) \/ ShutdownRetry(k)

Next ==
    \/ \E c \in Clients :
          \/ \E k \in Keys : AcquireStart(c, k)
          \/ ClientStep(c) \/ ModelFinish(c) \/ Cancel(c)
    \/ \E k \in Keys : LoadStep(k) \/ Invalidate(k)
    \/ \E h \in Handles : CallbackStep(h)
    \/ ShutdownBegin
    \/ ShutdownTimeout
    \/ ShutdownStep

\* Code that has started keeps running, generation ends, and armed timers
\* fire.  New requests, cancellation, invalidation and the start of
\* Shutdown are up to the environment and may never happen.
Fairness ==
    /\ \A c \in Clients : WF_vars(ClientStep(c))
    \* A sender blocked on krn.admissionCh is queued; Go hands a freed slot to
    \* the queued senders in order, so a later caller does not overtake it
    \* for ever.
    /\ \A c \in Clients : SF_vars(Admit(c))
    /\ \A c \in Clients : WF_vars(ModelFinish(c))
    /\ \A k \in Keys : WF_vars(LoadStep(k))
    \* The shared load arms maxEvictionWait once and keeps it across the
    \* passes of its loop, so a load that returns to the wait again and
    \* again is ended by it.  Without this, repeated Pool.Invalidate calls
    \* on an entry whose Unload keeps failing can remove the entry just
    \* before every lookup.
    /\ \A k \in Keys : SF_vars(LoadEvictTimeout(k))
    /\ \A h \in Handles : WF_vars(CallbackStep(h))
    \* Strong: without it, repeated
    \* Pool.Invalidate calls can clear a restored entry's eviction error just
    \* before every poll of Shutdown's loop. Do not require ShutdownTimeout.
    /\ SF_vars(ShutdownStep)

Spec == Init /\ [][Next]_vars /\ Fairness

-----------------------------------------------------------------------------
(* Safety.  Each of these must hold in every reachable state.              *)

\* 20.5.3: "eviction cannot destroy a context that is still in use."  No
\* native work runs on a handle whose native model was freed.
NoUseAfterFree == \A c \in Clients : NativeWork(c) => hst[hh[c]] # "freed"

\* Even a cancelled forwarder holds its permit until the model closes.
PermitCoversNativeWork == \A c \in Clients : NativeWork(c) => c \in Holders(hh[c])
NativeWorkOnLiveHandle == \A c \in Clients : NativeWork(c) => hst[hh[c]] = "live"

\* 20.5.3: "Coordinate unload with admission."  A request that is counted,
\* waiting for a permit or admitted is on a handle that is not marked.
AdmittedOnLiveHandle ==
    \A c \in Clients : pc[c] \in {"wait", "check", "run", "stream", "drain"} => hst[hh[c]] = "live"

\* 20.5.3: "The producer owns completion of its output."  A stream the
\* caller did not cancel ends with a terminal response before it closes.
StreamEndsWithTerminal == ~silent

\* A raw cache entry (GetExisting) can still be closed for admission.
\* This stronger historical diagnostic is not the contract of Acquire.
CacheHoldsUsable == \A k \in Keys : cache[k] # NoH => hst[cache[k]] = "live"

\* Both direct and post-flight hits check readiness and cancellation.
AcquireChecksReady == ~badHit

\* A closed handle in the cache has no counted request: acquireAdmission
\* refuses once the handle leaves modelReady, and UnloadIfIdle marks it only
\* when idle. So the flight never has calls to wait for here, and the entry
\* it retires is never refused as in use. The handle whose engine ended
\* under its callers is in batchseq/DeadEngine and speech/DeadSpeech.
\* https://github.com/ardanlabs/kronk/issues/1349
ClosedEntryIdle ==
    \A k \in Keys : cache[k] # NoH /\ hst[cache[k]] # "live" => Counted(cache[k]) = {}

\* Weaker: the cache never returns a handle whose native model is gone.
CacheHoldsAlive == \A k \in Keys : cache[k] # NoH => Alive(cache[k])

\* 20.5.2: "Do not report available memory while the backend still owns
\* it."  Every native model is covered by a reservation for its key.
ReservationCoversNative == \A h \in Handles : Alive(h) => hkey[h] \in reserved

\* The native models alive at once fit the budget, one per key.
NativeWithinBudget ==
    /\ Cardinality({h \in Handles : Alive(h)}) <= Budget
    /\ \A k \in Keys : Cardinality({h \in Handles : Alive(h) /\ hkey[h] = k}) <= 1

\* A pool ticket always stands for a reservation.
TicketsReserved == tickets \subseteq reserved

\* itemsInPool counts the tickets.
CounterMatchesTickets == items = Cardinality(tickets)

\* Validation failures retain a failed handle. A late store can also leave
\* a still-live, unpublished handle awaiting the shutdown worker.
RejectedRetained ==
    \A k \in Keys : rejected[k] # NoH =>
        /\ k \in reserved \ tickets /\ cache[k] = NoH
        /\ hkey[rejected[k]] = k /\ evc[rejected[k]] = "none"
        /\ hst[rejected[k]] = "failed" \/ (shut /\ hst[rejected[k]] = "live")
        /\ \A c \in Clients : hh[c] # rejected[k]

CapRespected == items + Cardinality(Pending) <= MaxItems

\* A failed eviction never puts its handle back over another entry, so no
\* CauseReplacement callback is needed in the model.
RestoreFindsSlotFree ==
    \A h \in Handles : evc[h] \notin {"none", "release"} => cache[hkey[h]] = NoH

\* Shutdown returning nil means every native model is freed.
ShutdownFreesAll == spc = "ok" => \A h \in Handles : ~Alive(h)

\* Shutdown returning nil means every reservation is released.
ShutdownReleasesAll == spc = "ok" => reserved = {}

\* Acquire never fails with an internal bookkeeping error.
NoDuplicateKeyError == ~dup

-----------------------------------------------------------------------------
(* Liveness.  Checked under Fairness.                                      *)

\* An eviction callback finishes.
EvictionEnds == \A h \in Handles : evc[h] # "none" ~> evc[h] = "none"

\* An Acquire returns.
AcquireReturns ==
    \A c \in Clients : pc[c] \in {"sf", "sf2", "result", "result2"} ~> pc[c] \in {"have", "idle"}

\* A request on a handle returns to its caller, and its permit and count
\* are released (they are derived from pc).
RequestReturns ==
    \A c \in Clients : pc[c] \in {"have", "wait", "check", "run", "stream", "drain"} ~> pc[c] = "idle"

\* Every stream the model runs ends.
ModelStreamEnds == \A c \in Clients : mstream[c] ~> ~mstream[c]

\* No caller timeout is required for progress; even a detached worker exits.
ShutdownEnds == spc \in {"loads", "detached", "items"} ~> spc \in {"ok", "err"}

\* After Shutdown returns nil, every reservation is eventually released.
ReservationsReleased == spc = "ok" ~> reserved = {}

\* Retrying eviction reaches Model.Unload again, even if that too times out.
RetryReachesModel ==
    \A h \in Handles : (hst[h] = "failed" /\ evc[h] = "queued") ~> evc[h] = "model"

\* Unconditional reclamation still fails: no retry is guaranteed and each
\* new Unload may itself time out. See LifecycleLive.cfg.
MarkedGetsFreed ==
    \A h \in Handles : hst[h] \in {"marked", "failed"} ~> hst[h] = "freed"
=============================================================================
