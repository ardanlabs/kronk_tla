----------------------------- MODULE DeadSpeech -----------------------------
(***************************************************************************)
(* One Kronk handle for a speech model, published in an open pool with TTL *)
(* disabled.  Speech.tla is the engine, Model.Speech and Model.Unload;     *)
(* this module adds the two layers above it, the same ones DeadEngine.tla  *)
(* adds to BatchSeq:                                                       *)
(*                                                                         *)
(*   sdk/pool/engine   Pool.Acquire (acquire.go: the fast GetEntry, the    *)
(*                     shared flight's GetIfPresent and InvalidateSync of  *)
(*                     a closed handle, the delivery GetEntryQuietly, each *)
(*                     with handleReady), Pool.invalidate and the eviction *)
(*                     callback (eviction.go: eviction and                 *)
(*                     restoreAfterFailedEviction).                        *)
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
(* Left out: the permit wait and its timeout (Admission.tla), cancelled    *)
(* Acquire calls, replacement loads and reservations (pool: this key is    *)
(* no longer tracked once the handle is retired), idle expiry (an          *)
(* Invalidate at any moment covers the callback it starts; a hit also      *)
(* refreshes the deadline, which this model cannot show) and Shutdown.     *)
(* Each flight is modelled per caller; singleflight shares the same reads. *)
(* A caller identity is used once.  A native failure that arrives after    *)
(* Model.Unload has stopped the engine is not counted as the engine's      *)
(* failure: stopErr is the stop, and the handle is already closing.        *)
(*                                                                         *)
(* Run:  the command is at the top of DeadSpeech.cfg                       *)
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
    late      \* late[c]: a caller already held the failure at that moment

poolVars == <<kstate, entry, evpc, apc, dead, late>>

\* TypeOK of Speech with the queue bounded, so Apalache can check it.
SpeechTypeOK ==
    /\ StateTypes
    /\ Len(queue) <= QueueCap
    /\ \A i \in DOMAIN queue : queue[i] \in Callers

PoolTypeOK ==
    /\ kstate \in {"ready", "unloading", "failed", "unloaded"}
    /\ entry \in {"cached", "evicting", "retired"}
    /\ evpc \in {"none", "read", "model", "wait"}
    /\ apc \in [Callers -> {"fast", "flight", "deliver", "hit", "in", "out",
                            "refused", "gone"}]
    /\ bad \in [Callers -> BOOLEAN]
    /\ dead \in [Callers -> BOOLEAN]
    /\ late \in [Callers -> BOOLEAN]

Begin ==
    /\ Init
    /\ kstate = "ready"
    /\ entry = "cached"
    /\ evpc = "none"
    /\ apc = [c \in Callers |-> "fast"]
    /\ bad = [c \in Callers |-> FALSE]
    /\ dead = [c \in Callers |-> FALSE]
    /\ late = [c \in Callers |-> FALSE]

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
    /\ UNCHANGED <<vars, bad, kstate, entry, evpc>>

\* The shared load.  A ready entry goes to delivery.  A closed one is
\* retired with InvalidateSync; c then gets an error or a replacement, not
\* this handle.  While the entry is evicting the flight waits on its ticket.
AcquireFlight(c) ==
    /\ apc[c] = "flight"
    /\ \/ /\ entry = "cached" /\ HandleReady
          /\ apc' = [apc EXCEPT ![c] = "deliver"]
          /\ UNCHANGED <<entry, evpc>>
       \/ /\ entry = "cached" /\ ~HandleReady
          /\ entry' = "evicting"
          /\ evpc' = "read"
          /\ apc' = [apc EXCEPT ![c] = "gone"]
       \/ /\ entry = "retired"
          /\ apc' = [apc EXCEPT ![c] = "gone"]
          /\ UNCHANGED <<entry, evpc>>
    /\ UNCHANGED <<vars, bad, kstate, dead, late>>

\* After the flight: GetEntryQuietly, then handleReady.  A miss retries the
\* flight; Go allows one retry and further attempts stand for new calls.
AcquireDeliver(c) ==
    /\ apc[c] = "deliver"
    /\ IF entry = "cached" /\ HandleReady
       THEN Hit(c)
       ELSE apc' = [apc EXCEPT ![c] = "flight"] /\ UNCHANGED <<dead, late>>
    /\ UNCHANGED <<vars, bad, kstate, entry, evpc>>

-----------------------------------------------------------------------------
(* Kronk.Speech on the handle Acquire returned. *)

\* acquireAdmission: one section of krn.shutdown.  It reads krn.state
\* alone, so a handle whose engine ended after the hit still admits c, and
\* run then answers with stopErr.  A closed handle answers
\* ErrModelUnavailable.
Admit(c) ==
    /\ apc[c] = "hit"
    /\ apc' = [apc EXCEPT ![c] = IF kstate = "ready" THEN "in" ELSE "refused"]
    /\ UNCHANGED <<vars, bad, kstate, entry, evpc, dead, late>>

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
    /\ UNCHANGED <<vars, bad, kstate, entry, evpc, dead, late>>

-----------------------------------------------------------------------------
(* Eviction of this entry. *)

\* Pool.Invalidate, InvalidateSync, idle expiry or evict-before-load: the
\* cache drops the entry and starts the callback.
Invalidate ==
    /\ entry = "cached"
    /\ entry' = "evicting"
    /\ evpc' = "read"
    /\ UNCHANGED <<vars, bad, kstate, apc, dead, late>>

\* eviction: active streams, or UnloadIfIdle returns (false, nil).
\* restoreAfterFailedEviction puts the entry back.
EvictBusy ==
    /\ evpc = "read"
    /\ Busy
    /\ entry' = "cached"
    /\ evpc' = "none"
    /\ UNCHANGED <<vars, bad, kstate, apc, dead, late>>

\* unload: idle under krn.shutdown, so state = modelUnloading.  A handle
\* whose earlier cleanup failed takes the same path.
EvictClose ==
    /\ evpc = "read"
    /\ ~Busy
    /\ kstate \in {"ready", "failed"}
    /\ kstate' = "unloading"
    /\ evpc' = "model"
    /\ UNCHANGED <<vars, bad, entry, apc, dead, late>>

\* unload calls Model.Unload.
EvictUnload ==
    /\ evpc = "model"
    /\ UnloadMark
    /\ evpc' = "wait"
    /\ UNCHANGED <<bad, kstate, entry, apc, dead, late>>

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
    /\ UNCHANGED <<vars, bad, apc, dead, late>>

\* unload stores modelUnloadFailed; restoreAfterFailedEviction.
EvictFailed ==
    /\ evpc = "wait"
    /\ upc = "failed"
    /\ kstate' = "failed"
    /\ entry' = "cached"
    /\ evpc' = "none"
    /\ UNCHANGED <<vars, bad, apc, dead, late>>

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
          \/ AcquireFast(c) \/ AcquireFlight(c) \/ AcquireDeliver(c)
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
=============================================================================
