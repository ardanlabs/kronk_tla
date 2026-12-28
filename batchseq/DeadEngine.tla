----------------------------- MODULE DeadEngine -----------------------------
(***************************************************************************)
(* One Kronk handle for an embedding, rerank or Decision model, published  *)
(* in an open pool with TTL disabled.  BatchSeq.tla is the engine and      *)
(* Model.Unload; this module adds the two layers above it that BatchSeq    *)
(* and the pool specs each leave to the other:                             *)
(*                                                                         *)
(*   sdk/pool/engine   Pool.Acquire (acquire.go: the fast GetEntry, the    *)
(*                     shared flight's GetIfPresent and InvalidateSync of  *)
(*                     a closed handle, the delivery GetEntryQuietly, each *)
(*                     with handleReady), Pool.invalidate and the eviction *)
(*                     callback (eviction.go: eviction and                 *)
(*                     restoreAfterFailedEviction).                        *)
(*   sdk/kronk         Kronk.Ready, acquireAdmission and releaseAdmission  *)
(*                     around nonStreaming (Embeddings, Rerank, Decision), *)
(*                     UnloadIfIdle and unload.                            *)
(*                                                                         *)
(* A fatal evaluation ends processLoop: terminate closes admission with    *)
(* the decode error and every later run gets that error from beginSubmit   *)
(* (batchseq_engine.go, decision_scheduler.go; BatchSeqKnown.cfg records   *)
(* this as intended "until the model is loaded again").  The question here *)
(* is who loads it again.  Kronk.Ready asks Model.Ready as well as         *)
(* krn.state, and Model.Ready is false once the engine's admission channel *)
(* is closed.  handleReady then sends the next Acquire to the flight,      *)
(* which retires the handle.  terminate closes admission before it answers *)
(* the jobs of the failed evaluation, so a caller that has the error and   *)
(* comes back for the same key is not given this handle again.             *)
(*                                                                         *)
(* Steps that merge several Go statements:                                 *)
(*   - Ready is one look.  Kronk.Ready holds krn.shutdown from the         *)
(*     krn.state read to the end of Model.Ready, and unload writes         *)
(*     krn.state under that lock.  Model.Ready reads Model.unloaded and    *)
(*     the admission channel in one section of readyMu, and Model.Unload   *)
(*     stores unloaded under readyMu.  Neither value Ready has read can    *)
(*     change before its last read, so the answer is the one a single      *)
(*     look at that moment gives.  The channel is not behind either lock:  *)
(*     it can close right after the look.                                  *)
(*   - A lookup reads the cache and Ready in one step, at the Ready read.  *)
(*     An engine failure is permanent, so a handle that was dead at the    *)
(*     cache read is dead at the Ready read.  Hits on an entry removed     *)
(*     between the two reads are left out; they return a ready handle.     *)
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
(* refreshes the deadline, which this model cannot show), Shutdown, and    *)
(* the speech engine, which speech/DeadSpeech.tla checks the same way.     *)
(* Each flight is modelled per caller.  A caller that joins another        *)
(* caller's flight shares its read, which may be older than the join.      *)
(* A request identity makes one call.  A caller whose call returned the    *)
(* fatal evaluation error calls Acquire once more; that second Acquire is  *)
(* followed as far as the handle it returns.                               *)
(*                                                                         *)
(* Run:  the command is at the top of DeadEngine.cfg and                   *)
(* DeadEngineBase.cfg                                                      *)
(***************************************************************************)
EXTENDS BatchSeq

\* No input has index zero.
\* @type: <<Int, Int>>;
EmptyRow == <<0, 0>>

\* Without token-limit deferrals every planning step takes one input, so two
\* steps build any schedule and the third finds nothing left.
ASSUME /\ ~TokenLimitSplits
       /\ Cardinality(Requests) * MaxItems <= 2

Done(p, n, e, d, b) == {[entries |-> e, remaining |-> d \o p, next |-> n]}
Third(p, n, e, d, b) == PlanStep(Done, p, n, e, d, b)
Second(p, n, e, d, b) == PlanStep(Third, p, n, e, d, b)
Plans(p, n, e, d, b) == PlanStep(Second, p, n, e, d, b)

VARIABLES
    \* @type: Str;
    kstate,   \* Kronk.state
    \* @type: Str;
    entry,    \* the pool's cache entry for this key
    \* @type: Str;
    evpc,     \* where the eviction callback is
    \* @type: Int -> Str;
    apc,      \* apc[r]: where r is in Pool.Acquire and Kronk admission
    \* @type: Int -> Bool;
    dead,     \* dead[r]: the engine had ended when Acquire gave r the handle
    \* @type: Int -> Bool;
    retry     \* retry[r]: r has the fatal evaluation error and acquired again

poolVars == <<kstate, entry, evpc, apc, dead, retry>>

\* @type: (Set(a)) => Set(Seq(a));
UpToTwo(S) == {<<>>} \cup {<<x>> : x \in S} \cup {<<x, y>> : x, y \in S}

\* TypeOK of BatchSeq with the sequences bounded, so Apalache can check it.
\* Two callers with one input each never fill a sequence past two.
SeqTypeOK ==
    /\ StateTypes
    /\ queue \in UpToTwo(Requests)
    /\ active \in UpToTwo(Requests)
    /\ entries \in UpToTwo(Inputs)

PoolTypeOK ==
    /\ kstate \in {"ready", "unloading", "failed", "unloaded"}
    /\ entry \in {"cached", "evicting", "retired"}
    /\ evpc \in {"none", "read", "model", "wait"}
    /\ apc \in [Requests -> {"fast", "flight", "deliver", "hit", "in", "out",
                             "refused", "gone"}]
    /\ dead \in [Requests -> BOOLEAN]
    /\ retry \in [Requests -> BOOLEAN]

Begin ==
    /\ Init
    /\ kstate = "ready"
    /\ entry = "cached"
    /\ evpc = "none"
    /\ apc = [r \in Requests |-> "fast"]
    /\ dead = [r \in Requests |-> FALSE]
    /\ retry = [r \in Requests |-> FALSE]

\* terminate has closed admission with the evaluation error.  From here
\* beginSubmit refuses every run with that error; nothing reopens it.
EngineDead == ~accepting /\ engErr = "decode"

\* sdk/kronk/kronk.go: Ready is krn.state == modelReady and Model.Ready,
\* both under krn.shutdown.  sdk/pool/engine/acquire.go: handleReady calls
\* it.
HandleReady == kstate = "ready" /\ ModelReady

\* Kronk.activeStreams > 0.
Busy == \E r \in Requests : apc[r] = "in"

\* Acquire returns the cached handle to r.
Hit(r) ==
    /\ apc' = [apc EXCEPT ![r] = "hit"]
    /\ dead' = [dead EXCEPT ![r] = EngineDead]

-----------------------------------------------------------------------------
(* Pool.Acquire for this key. *)

\* The fast path: GetEntry, then handleReady.
AcquireFast(r) ==
    /\ apc[r] = "fast"
    /\ IF entry = "cached" /\ HandleReady
       THEN Hit(r)
       ELSE apc' = [apc EXCEPT ![r] = "flight"] /\ UNCHANGED dead
    /\ UNCHANGED <<vars, kstate, entry, evpc, retry>>

\* The shared load.  A ready entry goes to delivery.  A closed one is
\* retired with InvalidateSync; r then gets an error or a replacement, not
\* this handle.  While the entry is evicting the flight waits on its ticket.
\* singleflight can also give r the answer of a flight that found the entry
\* ready before r joined: r goes to delivery without a read of its own.
AcquireFlight(r) ==
    /\ apc[r] = "flight"
    /\ \/ /\ entry = "cached" /\ HandleReady
          /\ apc' = [apc EXCEPT ![r] = "deliver"]
          /\ UNCHANGED <<entry, evpc>>
       \/ /\ \E q \in Requests \ {r} : apc[q] = "deliver"
          /\ apc' = [apc EXCEPT ![r] = "deliver"]
          /\ UNCHANGED <<entry, evpc>>
       \/ /\ entry = "cached" /\ ~HandleReady
          /\ entry' = "evicting"
          /\ evpc' = "read"
          /\ apc' = [apc EXCEPT ![r] = "gone"]
       \/ /\ entry = "retired"
          /\ apc' = [apc EXCEPT ![r] = "gone"]
          /\ UNCHANGED <<entry, evpc>>
    /\ UNCHANGED <<vars, kstate, dead, retry>>

\* After the flight: GetEntryQuietly, then handleReady.  A miss retries the
\* flight; Go allows one retry and further attempts stand for new calls.
AcquireDeliver(r) ==
    /\ apc[r] = "deliver"
    /\ IF entry = "cached" /\ HandleReady
       THEN Hit(r)
       ELSE apc' = [apc EXCEPT ![r] = "flight"] /\ UNCHANGED dead
    /\ UNCHANGED <<vars, kstate, entry, evpc, retry>>

-----------------------------------------------------------------------------
(* Kronk.Embeddings, Rerank or Decision on the handle Acquire returned. *)

\* acquireAdmission: one section of krn.shutdown.  A closed handle answers
\* ErrModelUnavailable.  It reads krn.state only, not Model.Ready.  A second
\* Acquire ends at the handle it returns.
Admit(r) ==
    /\ apc[r] = "hit"
    /\ ~retry[r]
    /\ apc' = [apc EXCEPT ![r] = IF kstate = "ready" THEN "in" ELSE "refused"]
    /\ UNCHANGED <<vars, kstate, entry, evpc, dead, retry>>

\* The model call inside nonStreaming.
Call(r) ==
    /\ apc[r] = "in"
    /\ Start(r) \/ CallStep(r) \/ Cancel(r)
    /\ UNCHANGED poolVars

\* The deferred releaseAdmission.
Release(r) ==
    /\ apc[r] = "in"
    /\ pc[r] = "done"
    /\ apc' = [apc EXCEPT ![r] = "out"]
    /\ UNCHANGED <<vars, kstate, entry, evpc, dead, retry>>

\* The call returned the fatal evaluation error, which the caller has once
\* releaseAdmission has run, and the caller asks the pool for the same key
\* again.
Reacquire(r) ==
    /\ apc[r] = "out"
    /\ outcome[r] \in FatalResults
    /\ ~retry[r]
    /\ apc' = [apc EXCEPT ![r] = "fast"]
    /\ retry' = [retry EXCEPT ![r] = TRUE]
    /\ UNCHANGED <<vars, kstate, entry, evpc, dead>>

-----------------------------------------------------------------------------
(* Eviction of this entry. *)

\* Pool.Invalidate, InvalidateSync, idle expiry or evict-before-load: the
\* cache drops the entry and starts the callback.
Invalidate ==
    /\ entry = "cached"
    /\ entry' = "evicting"
    /\ evpc' = "read"
    /\ UNCHANGED <<vars, kstate, apc, dead, retry>>

\* eviction: active streams, or UnloadIfIdle returns (false, nil).
\* restoreAfterFailedEviction puts the entry back.
EvictBusy ==
    /\ evpc = "read"
    /\ Busy
    /\ entry' = "cached"
    /\ evpc' = "none"
    /\ UNCHANGED <<vars, kstate, apc, dead, retry>>

\* unload: idle under krn.shutdown, so state = modelUnloading.  A handle
\* whose earlier cleanup failed takes the same path.
EvictClose ==
    /\ evpc = "read"
    /\ ~Busy
    /\ kstate \in {"ready", "failed"}
    /\ kstate' = "unloading"
    /\ evpc' = "model"
    /\ UNCHANGED <<vars, entry, apc, dead, retry>>

\* unload calls Model.Unload.
EvictUnload ==
    /\ evpc = "model"
    /\ UnloadMark
    /\ evpc' = "wait"
    /\ UNCHANGED <<kstate, entry, apc, dead, retry>>

\* Model.Unload runs; the callback's five seconds can end it.
EvictModel ==
    /\ evpc = "wait"
    /\ UnloadStep \/ UnloadTimeout
    /\ UNCHANGED poolVars

\* unload stores modelUnloaded; releaseTicket.
EvictDone ==
    /\ evpc = "wait"
    /\ upc = "done"
    /\ kstate' = "unloaded"
    /\ entry' = "retired"
    /\ evpc' = "none"
    /\ UNCHANGED <<vars, apc, dead, retry>>

\* unload stores modelUnloadFailed; restoreAfterFailedEviction.
EvictFailed ==
    /\ evpc = "wait"
    /\ upc = "failed"
    /\ kstate' = "failed"
    /\ entry' = "cached"
    /\ evpc' = "none"
    /\ UNCHANGED <<vars, apc, dead, retry>>

\* processLoop: the engine goroutine of BatchSeq.tla.
Engine == EngineStep(Plans) /\ UNCHANGED poolVars

Step ==
    \/ \E r \in Requests :
          \/ AcquireFast(r) \/ AcquireFlight(r) \/ AcquireDeliver(r)
          \/ Admit(r) \/ Call(r) \/ Release(r) \/ Reacquire(r)
    \/ Engine
    \/ Invalidate \/ EvictBusy \/ EvictClose \/ EvictUnload \/ EvictModel
    \/ EvictDone \/ EvictFailed

-----------------------------------------------------------------------------
(* Rules. *)

\* Only the callback closes the handle, and only while the entry is out.
ClosedByCallback ==
    /\ kstate = "unloading" <=> evpc \in {"model", "wait"}
    /\ evpc # "none" <=> entry = "evicting"

\* 20.5.3: eviction cannot destroy a context an admitted request may use.
AdmittedOnOpenHandle ==
    \A r \in Requests : apc[r] = "in" => kstate = "ready" /\ ~unloaded /\ ~ctxFreed

RetireOnlyAfterCleanup == entry = "retired" => kstate = "unloaded" /\ ctxFreed

\* A same-key Acquire must not hand out a handle whose engine has already
\* ended: every call on it gets the old evaluation error.  The handle is
\* not a lease (20.5.2), so an engine that fails after the hit is allowed.
\* Ready reads the channel terminate closes, so this holds wherever a
\* lookup calls handleReady before it returns the entry.
NoDeadHit == \A r \in Requests : ~dead[r]

\* terminate: "Close admission before any caller can observe the failure
\* and reacquire."  A caller that has the fatal evaluation error from this
\* handle and calls Acquire for the same key again gets a replacement or
\* an error, not this handle.
NoHitAfterError == \A r \in Requests : retry[r] => apc[r] # "hit"
=============================================================================
