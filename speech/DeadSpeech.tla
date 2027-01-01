----------------------------- MODULE DeadSpeech -----------------------------
(***************************************************************************)
(* One Kronk handle for a speech model, published in an open pool with TTL *)
(* disabled.  Speech.tla is the engine, Model.Speech and Model.Unload;     *)
(* this module adds the two layers above it, the same ones DeadEngine.tla  *)
(* adds to BatchSeq:                                                       *)
(*                                                                         *)
(*   sdk/pool/engine   Pool.Acquire (acquire.go: the fast GetEntry, the    *)
(*                     shared flight's loop that retires a closed handle,  *)
(*                     the delivery GetEntryQuietly, each lookup with      *)
(*                     handleReady), Pool.invalidate and Pool.ticket       *)
(*                     (pool.go) and the eviction callback (eviction.go:   *)
(*                     eviction, restoreAfterFailedEviction and            *)
(*                     releaseTicket).                                     *)
(*   sdk/kronk         Kronk.Ready, acquireAdmission and releaseAdmission  *)
(*                     around nonStreaming (Kronk.Speech), UnloadIfIdle    *)
(*                     and unload.                                         *)
(*   sdk/kronk/model   Model.Ready (model.go).                             *)
(*                                                                         *)
(* A fatal step, or a failed execution.Reset in finish, calls              *)
(* speechEngine.shutdown: stopCh is closed and every later run gets        *)
(* stopErr.  Nothing reopens the engine, so the handle is of no further    *)
(* use and only a new load can serve the key.  Kronk.Ready is              *)
(* krn.state == modelReady and Model.Ready, and Model.Ready answers false  *)
(* once Model.unloaded is set or stopCh is closed.  handleReady calls      *)
(* Kronk.Ready, so Acquire retires the handle instead of returning it.     *)
(*                                                                         *)
(* The flight retires a closed handle only once its calls have returned.   *)
(* Each round it takes the key's ticket, reads the cache and, for a closed *)
(* entry with no active call, invalidates it and waits for that eviction.  *)
(* A callback that finds a call admitted meanwhile restores the entry with *)
(* ErrModelInUse; the flight then waits for a 10 ms tick and looks again.  *)
(* Only an unload that failed for another reason ends the flight with an   *)
(* error (issue 1349: before, every refusal did).                          *)
(*                                                                         *)
(* shutdown runs before the send in finish (Speech.tla keeps both in one   *)
(* step), so stopCh is closed before any caller can hold the failure.      *)
(*                                                                         *)
(* Steps that merge several Go statements:                                 *)
(*   - A lookup reads the cache and Ready in one step, at the read of      *)
(*     stopCh.  Kronk.Ready holds krn.shutdown, so krn.state cannot change *)
(*     inside it; Model.Unload sets unloaded under readyMu, which          *)
(*     Model.Ready holds from its read of unloaded to its read of stopCh.  *)
(*     A closed stopCh stays closed.  Hits on an entry removed between the *)
(*     cache read and the Ready read are left out; they return a ready     *)
(*     handle.                                                             *)
(*   - EvictBusy and EvictClose: the callback's ActiveStreams read and the *)
(*     check UnloadIfIdle repeats under krn.shutdown.  Either read alone   *)
(*     refuses, so one read at the time of the refusing one is the same.   *)
(*     drain.Wait then sees zero: admission closed under the same lock.    *)
(*   - EvictDone and EvictFailed: unload stores the final state and the    *)
(*     callback releases the ticket or restores the entry.  Until then     *)
(*     the entry is absent and the state is modelUnloading either way.     *)
(*                                                                         *)
(*   - FlightAct: the ActiveStreams read and Pool.invalidate.  A call      *)
(*     admitted between the two is one the callback's own read sees, and   *)
(*     an admission after this step gives the same run.                    *)
(*                                                                         *)
(* A ticket is known by what a flight holding it sees: still open, or      *)
(* closed by restoreAfterFailedEviction (ErrModelInUse or the unload       *)
(* error) or by releaseTicket.  A restore also makes a new ticket, which   *)
(* later snapshots get.                                                    *)
(*                                                                         *)
(* Left out: the permit wait and its timeout (Admission.tla), cancelled    *)
(* Acquire calls, replacement loads and reservations (pool: this key is    *)
(* no longer tracked once the handle is retired), idle expiry (an          *)
(* Invalidate at any moment covers the callback it starts; a hit also      *)
(* refreshes the deadline, which this model cannot show), Shutdown, and    *)
(* the flight's 60 s limit on its waits: AcquireReturns shows it is not    *)
(* needed while calls return and the callback finishes.                    *)
(* Each flight is modelled per caller; singleflight shares the same reads, *)
(* so two callers here can stand for one flight or for two in a row.       *)
(* A caller identity is used once.  A native failure that arrives after    *)
(* Model.Unload has stopped the engine is not counted as the engine's      *)
(* failure: stopErr is the stop, and the handle is already closing.        *)
(*                                                                         *)
(* Run:  the commands are at the top of DeadSpeech.cfg and                 *)
(*       DeadSpeechLive.cfg                                                *)
(***************************************************************************)
EXTENDS Speech

VARIABLES
    \* @type: Str;
    kstate,   \* Kronk.state
    \* @type: Str;
    entry,    \* the pool's cache entry for this key
    \* @type: Str;
    evpc,     \* where the eviction callback is
    \* @type: Str -> Str;
    apc,      \* apc[c]: where c is in Pool.Acquire and Kronk admission
    \* @type: Str -> Bool;
    bad,      \* bad[c]: the result sent to c is the engine's failure
    \* @type: Str -> Bool;
    dead,     \* dead[c]: the engine had ended when Acquire gave c the handle
    \* @type: Str -> Bool;
    late,     \* late[c]: a caller already held the failure at that moment
    \* @type: Str -> Str;
    tk,       \* tk[c]: the ticket c's flight holds (t)
    \* @type: Str -> Bool;
    ex,       \* ex[c]: the flight's last GetIfPresent found the entry
    \* @type: Str -> Bool;
    fbusy,    \* fbusy[c]: the flight's busy flag
    \* @type: Str -> Bool;
    ret,      \* ret[c]: the flight invalidated the entry this round (retiring)
    \* @type: Str -> Bool;
    rc        \* rc[c]: the flight's recheck ticker is armed

flVars == <<tk, ex, fbusy, ret, rc>>
poolVars == <<kstate, entry, evpc, apc, dead, late, flVars>>
allVars == <<vars, bad, poolVars>>

\* c is inside the shared load's loop.
InFlight(c) == apc[c] \in {"flight", "look", "act", "wait"}

\* TypeOK of Speech with the queue bounded, so Apalache can check it.
SpeechTypeOK ==
    /\ StateTypes
    /\ Len(queue) <= QueueCap
    /\ \A i \in DOMAIN queue : queue[i] \in Callers

PoolTypeOK ==
    /\ kstate \in {"ready", "unloading", "failed", "unloaded"}
    /\ entry \in {"cached", "evicting", "retired"}
    /\ evpc \in {"none", "read", "model", "wait"}
    /\ apc \in [Callers -> {"fast", "flight", "look", "act", "wait", "deliver",
                            "hit", "in", "out", "refused", "gone", "error"}]
    /\ bad \in [Callers -> BOOLEAN]
    /\ dead \in [Callers -> BOOLEAN]
    /\ late \in [Callers -> BOOLEAN]
    /\ tk \in [Callers -> {"nil", "open", "inuse", "unload", "released"}]
    /\ ex \in [Callers -> BOOLEAN]
    /\ fbusy \in [Callers -> BOOLEAN]
    /\ ret \in [Callers -> BOOLEAN]
    /\ rc \in [Callers -> BOOLEAN]

Begin ==
    /\ Init
    /\ kstate = "ready"
    /\ entry = "cached"
    /\ evpc = "none"
    /\ apc = [c \in Callers |-> "fast"]
    /\ bad = [c \in Callers |-> FALSE]
    /\ dead = [c \in Callers |-> FALSE]
    /\ late = [c \in Callers |-> FALSE]
    /\ tk = [c \in Callers |-> "nil"]
    /\ ex = [c \in Callers |-> FALSE]
    /\ fbusy = [c \in Callers |-> FALSE]
    /\ ret = [c \in Callers |-> FALSE]
    /\ rc = [c \in Callers |-> FALSE]

\* shutdown has closed stopCh for a native failure.  From here run refuses
\* every job with stopErr; nothing reopens the engine.
EngineDead == ~accepting /\ stopErr \in {"fatal", "reset"}

\* sdk/kronk/model/model.go: Model.Ready, one section of readyMu.  False
\* once unloaded is set; else false once stopCh is closed.
ModelReady == ~unloaded /\ accepting

\* sdk/kronk/kronk.go: Ready is krn.state == modelReady and Model.Ready,
\* under krn.shutdown.  sdk/pool/engine/acquire.go: handleReady calls it.
HandleReady == kstate = "ready" /\ ModelReady

\* Kronk.activeStreams > 0.
Busy == \E c \in Callers : apc[c] = "in"

\* Kronk.Speech returned the engine's failure to c: the result finish or
\* the stop branch sent, or stopErr from run's own look at the engine.  A
\* caller whose context ended gets the context's error instead.
GotFailure(c) ==
    /\ pc[c] \in {"ret", "done"}
    /\ \/ how[c] = "result" /\ bad[c]
       \/ how[c] = "stopped" /\ stopErr \in {"fatal", "reset"}

\* Acquire returns the cached handle to c.
Hit(c) ==
    /\ apc' = [apc EXCEPT ![c] = "hit"]
    /\ dead' = [dead EXCEPT ![c] = EngineDead]
    /\ late' = [late EXCEPT ![c] = \E d \in Callers : GotFailure(d)]

-----------------------------------------------------------------------------
(* Pool.Acquire for this key. *)

\* The fast path: GetEntry, then handleReady.
AcquireFast(c) ==
    /\ apc[c] = "fast"
    /\ IF entry = "cached" /\ HandleReady
       THEN Hit(c)
       ELSE apc' = [apc EXCEPT ![c] = "flight"] /\ UNCHANGED <<dead, late>>
    /\ UNCHANGED <<vars, bad, kstate, entry, evpc, flVars>>

\* The shared load, at the top of its loop: Pool.ticket snapshots the key's
\* ticket before the cache read.  The key has one from storeLoaded until
\* releaseTicket.
FlightTicket(c) ==
    /\ apc[c] = "flight"
    /\ apc' = [apc EXCEPT ![c] = "look"]
    /\ tk' = [tk EXCEPT ![c] = IF entry = "retired" THEN "nil" ELSE "open"]
    /\ UNCHANGED <<vars, bad, kstate, entry, evpc, dead, late, ex, fbusy, ret, rc>>

\* GetIfPresent, then handleReady.  A ready entry ends the flight and goes
\* to delivery.
FlightLook(c) ==
    /\ apc[c] = "look"
    /\ IF entry = "cached" /\ HandleReady
       THEN /\ apc' = [apc EXCEPT ![c] = "deliver"]
            /\ tk' = [tk EXCEPT ![c] = "nil"]
            /\ fbusy' = [fbusy EXCEPT ![c] = FALSE]
            /\ rc' = [rc EXCEPT ![c] = FALSE]
            /\ UNCHANGED ex
       ELSE /\ apc' = [apc EXCEPT ![c] = "act"]
            /\ ex' = [ex EXCEPT ![c] = entry = "cached"]
            /\ UNCHANGED <<tk, fbusy, rc>>
    /\ UNCHANGED <<vars, bad, kstate, entry, evpc, dead, late, ret>>

\* retiring is exists, not busy and h.ActiveStreams() == 0.  A retiring
\* flight calls Pool.invalidate: the cache drops the entry, the callback
\* starts, and the flight holds the ticket of that eviction and stops its
\* recheck ticker.  invalidate on a key that has left the cache since the
\* read returns the ticket of the eviction in flight, or none once it is
\* released.  With no ticket the flight goes on to load a replacement.
\* Otherwise it arms the recheck when it is not retiring and the entry
\* exists (TTL is disabled here) and waits.
FlightAct(c) ==
    /\ apc[c] = "act"
    /\ LET retiring == ex[c] /\ ~fbusy[c] /\ ~Busy
           t == IF ~retiring THEN tk[c]
                ELSE IF entry = "retired" THEN "nil" ELSE "open"
       IN /\ IF retiring /\ entry = "cached"
             THEN entry' = "evicting" /\ evpc' = "read"
             ELSE UNCHANGED <<entry, evpc>>
          /\ IF t = "nil"
             THEN /\ apc' = [apc EXCEPT ![c] = "gone"]
                  /\ tk' = [tk EXCEPT ![c] = "nil"]
                  /\ ex' = [ex EXCEPT ![c] = FALSE]
                  /\ fbusy' = [fbusy EXCEPT ![c] = FALSE]
                  /\ ret' = [ret EXCEPT ![c] = FALSE]
                  /\ rc' = [rc EXCEPT ![c] = FALSE]
             ELSE /\ apc' = [apc EXCEPT ![c] = "wait"]
                  /\ tk' = [tk EXCEPT ![c] = t]
                  /\ ret' = [ret EXCEPT ![c] = retiring]
                  /\ rc' = [rc EXCEPT ![c] = ~retiring /\ (rc[c] \/ ex[c])]
                  /\ UNCHANGED <<ex, fbusy>>
    /\ UNCHANGED <<vars, bad, kstate, dead, late>>

\* The select.  A closed ticket sets busy for ErrModelInUse; a retiring
\* flight returns any other unload error ("acquire: retire closed handle").
\* The recheck tick clears busy.  Either way the loop starts over.
FlightWait(c) ==
    /\ apc[c] = "wait"
    /\ \/ /\ tk[c] \in {"inuse", "unload", "released"}
          /\ IF ret[c] /\ tk[c] = "unload"
             THEN /\ apc' = [apc EXCEPT ![c] = "error"]
                  /\ fbusy' = [fbusy EXCEPT ![c] = FALSE]
                  /\ rc' = [rc EXCEPT ![c] = FALSE]
                  /\ UNCHANGED tk
             ELSE /\ apc' = [apc EXCEPT ![c] = "flight"]
                  /\ fbusy' = [fbusy EXCEPT ![c] = tk[c] = "inuse"]
                  /\ tk' = [tk EXCEPT ![c] = "nil"]
                  /\ UNCHANGED rc
       \/ /\ rc[c]
          /\ apc' = [apc EXCEPT ![c] = "flight"]
          /\ fbusy' = [fbusy EXCEPT ![c] = FALSE]
          /\ tk' = [tk EXCEPT ![c] = "nil"]
          /\ UNCHANGED rc
    /\ ex' = [ex EXCEPT ![c] = FALSE]
    /\ ret' = [ret EXCEPT ![c] = FALSE]
    /\ UNCHANGED <<vars, bad, kstate, entry, evpc, dead, late>>

Flight(c) == FlightTicket(c) \/ FlightLook(c) \/ FlightAct(c) \/ FlightWait(c)

\* After the flight: GetEntryQuietly, then handleReady.  A miss retries the
\* flight; Go allows one retry and further attempts stand for new calls.
AcquireDeliver(c) ==
    /\ apc[c] = "deliver"
    /\ IF entry = "cached" /\ HandleReady
       THEN Hit(c)
       ELSE apc' = [apc EXCEPT ![c] = "flight"] /\ UNCHANGED <<dead, late>>
    /\ UNCHANGED <<vars, bad, kstate, entry, evpc, flVars>>

-----------------------------------------------------------------------------
(* Kronk.Speech on the handle Acquire returned. *)

\* acquireAdmission: one section of krn.shutdown.  It reads krn.state
\* alone, so a handle whose engine ended after the hit still admits c, and
\* run then answers with stopErr.  A closed handle answers
\* ErrModelUnavailable.
Admit(c) ==
    /\ apc[c] = "hit"
    /\ apc' = [apc EXCEPT ![c] = IF kstate = "ready" THEN "in" ELSE "refused"]
    /\ UNCHANGED <<vars, bad, kstate, entry, evpc, dead, late, flVars>>

\* Model.Speech inside nonStreaming.
Call(c) ==
    /\ apc[c] = "in"
    /\ Start(c) \/ CallStep(c) \/ Cancel(c)
    /\ UNCHANGED <<poolVars, bad>>

\* The deferred releaseAdmission.
Release(c) ==
    /\ apc[c] = "in"
    /\ pc[c] = "done"
    /\ apc' = [apc EXCEPT ![c] = "out"]
    /\ UNCHANGED <<vars, bad, kstate, entry, evpc, dead, late, flVars>>

-----------------------------------------------------------------------------
(* Eviction of this entry. *)

\* restoreAfterFailedEviction and releaseTicket close the key's ticket
\* with the callback's answer.  Every flight that holds it sees that answer.
\* @type: (Str) => Str -> Str;
Closed(err) == [c \in Callers |-> IF tk[c] = "open" THEN err ELSE tk[c]]

\* Pool.Invalidate, InvalidateSync, idle expiry or evict-before-load: the
\* cache drops the entry and starts the callback.
Invalidate ==
    /\ entry = "cached"
    /\ entry' = "evicting"
    /\ evpc' = "read"
    /\ UNCHANGED <<vars, bad, kstate, apc, dead, late, flVars>>

\* eviction: active streams, or UnloadIfIdle returns (false, nil).
\* restoreAfterFailedEviction puts the entry back, closes the ticket with
\* ErrModelInUse and makes a new one.
EvictBusy ==
    /\ evpc = "read"
    /\ Busy
    /\ entry' = "cached"
    /\ evpc' = "none"
    /\ tk' = Closed("inuse")
    /\ UNCHANGED <<vars, bad, kstate, apc, dead, late, ex, fbusy, ret, rc>>

\* unload: idle under krn.shutdown, so state = modelUnloading.  A handle
\* whose earlier cleanup failed takes the same path.
EvictClose ==
    /\ evpc = "read"
    /\ ~Busy
    /\ kstate \in {"ready", "failed"}
    /\ kstate' = "unloading"
    /\ evpc' = "model"
    /\ UNCHANGED <<vars, bad, entry, apc, dead, late, flVars>>

\* unload calls Model.Unload.
EvictUnload ==
    /\ evpc = "model"
    /\ UnloadMark
    /\ evpc' = "wait"
    /\ UNCHANGED <<bad, kstate, entry, apc, dead, late, flVars>>

\* Model.Unload runs; the callback's five seconds can end it.
EvictModel ==
    /\ evpc = "wait"
    /\ UnloadStep \/ StopTimeout \/ StreamsTimeout
    /\ UNCHANGED <<poolVars, bad>>

\* unload stores modelUnloaded; releaseTicket.
EvictDone ==
    /\ evpc = "wait"
    /\ upc = "done"
    /\ kstate' = "unloaded"
    /\ entry' = "retired"
    /\ evpc' = "none"
    /\ tk' = Closed("released")
    /\ UNCHANGED <<vars, bad, apc, dead, late, ex, fbusy, ret, rc>>

\* unload stores modelUnloadFailed; restoreAfterFailedEviction closes the
\* ticket with the unload error.
EvictFailed ==
    /\ evpc = "wait"
    /\ upc = "failed"
    /\ kstate' = "failed"
    /\ entry' = "cached"
    /\ evpc' = "none"
    /\ tk' = Closed("unload")
    /\ UNCHANGED <<vars, bad, apc, dead, late, ex, fbusy, ret, rc>>

\* processLoop: the engine goroutine of Speech.tla.  The step that shuts
\* the engine down sends its own job the failure (finish), and the stop
\* branch sends stopErr to every job still in a slot or on the queue.
Engine ==
    /\ LoopStep
    /\ bad' = [c \in Callers |->
                 bad[c] \/ (sends'[c] > sends[c] /\ EngineDead')]
    /\ UNCHANGED poolVars

Step ==
    \/ \E c \in Callers :
          \/ AcquireFast(c) \/ Flight(c) \/ AcquireDeliver(c)
          \/ Admit(c) \/ Call(c) \/ Release(c)
    \/ Engine
    \/ Invalidate \/ EvictBusy \/ EvictClose \/ EvictUnload \/ EvictModel
    \/ EvictDone \/ EvictFailed

-----------------------------------------------------------------------------
(* Rules. *)

\* Only the callback closes the handle, and only while the entry is out.
ClosedByCallback ==
    /\ kstate = "unloading" <=> evpc \in {"model", "wait"}
    /\ evpc # "none" <=> entry = "evicting"

\* 20.5.3: eviction cannot free an engine an admitted request may use.
AdmittedOnOpenHandle ==
    \A c \in Callers : apc[c] = "in" => kstate = "ready" /\ ~unloaded /\ ~freed

RetireOnlyAfterCleanup == entry = "retired" => kstate = "unloaded" /\ freed

\* A same-key Acquire must not hand out a handle whose engine has already
\* ended: every call on it gets the old failure.  The handle is not a lease
\* (20.5.2), so an engine that fails after the hit is allowed.
NoDeadHit == \A c \in Callers : ~dead[c]

\* The caller's side of the same rule: once Kronk.Speech has returned the
\* engine's failure to anyone, no Acquire hands this handle out again.  It
\* holds because shutdown closes stopCh before finish sends the result.
NoHitAfterFailure == \A c \in Callers : ~late[c]

\* Issue 1349.  The flight fails with "retire closed handle" only for an
\* unload that failed; calls still active on the closed handle are not an
\* error of the next Acquire.
RetireFailsOnlyOnUnloadError ==
    \A c \in Callers : apc[c] = "error" => tk[c] = "unload"

\* A flight in its select can be woken: its ticket is closed, its recheck
\* ticker is armed, or the eviction that closes its ticket is in flight.
WaitCanWake ==
    \A c \in Callers :
        apc[c] = "wait" /\ tk[c] = "open" /\ ~rc[c] => entry = "evicting"

-----------------------------------------------------------------------------
(* Liveness.  Checked under LiveFair. *)

\* Code that has started keeps running: Acquire, admission, the call, the
\* engine and the eviction callback.  Invalidate, cancellation and the end
\* of the callback's five seconds are up to the environment.
LiveFair ==
    /\ \A c \in Callers :
          /\ WF_allVars(AcquireFast(c) \/ Flight(c) \/ AcquireDeliver(c))
          /\ WF_allVars(Admit(c) \/ Release(c))
          /\ WF_allVars(apc[c] = "in" /\ (Start(c) \/ CallStep(c))
                          /\ UNCHANGED <<poolVars, bad>>)
    /\ WF_allVars(Engine)
    /\ WF_allVars(EvictBusy \/ EvictClose \/ EvictUnload \/ EvictDone
                    \/ EvictFailed)
    /\ WF_allVars(evpc = "wait" /\ UnloadStep /\ UNCHANGED <<poolVars, bad>>)

LiveSpec == Begin /\ [][Step]_allVars /\ LiveFair

\* Every Acquire returns without the flight's 60 s limit: the handle, a
\* replacement load, or the error of a failed unload.  A flight that did
\* not start the eviction looks again when it fails, so an Invalidate from
\* outside before every look, each with an unload that times out, can keep
\* it going; the rule is for runs where those stop.
AcquireReturns ==
    <>[][~Invalidate]_allVars =>
        \A c \in Callers :
            apc[c] \in {"fast", "flight", "look", "act", "wait", "deliver"}
                ~> apc[c] \in {"hit", "gone", "error"}
=============================================================================
