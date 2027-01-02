----------------------------- MODULE DeadEngine -----------------------------
(***************************************************************************)
(* One Kronk handle for an embedding, rerank or Decision model, published  *)
(* in an open pool with TTL disabled.  BatchSeq.tla is the engine and      *)
(* Model.Unload; this module adds the two layers above it that BatchSeq    *)
(* and the pool specs each leave to the other:                             *)
(*                                                                         *)
(*   sdk/pool/engine   Pool.Acquire (acquire.go: the fast GetEntry, the    *)
(*                     shared flight's loop that retires a closed handle,  *)
(*                     the delivery GetEntryQuietly, each lookup with      *)
(*                     handleReady), Pool.invalidate and Pool.ticket       *)
(*                     (pool.go) and the eviction callback (eviction.go:   *)
(*                     eviction, restoreAfterFailedEviction and            *)
(*                     releaseTicket).                                     *)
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
(* The flight retires a closed handle only once its calls have returned.   *)
(* Each round it takes the key's ticket, reads the cache and, for a closed *)
(* entry with no active call, invalidates it and waits for that eviction.  *)
(* A callback that finds a call admitted meanwhile restores the entry with *)
(* ErrModelInUse; the flight then waits for a 10 ms tick and looks again.  *)
(* Only an unload that failed for another reason ends the flight with an   *)
(* error (issue 1349: before, every refusal did, so the requests that      *)
(* arrived while the failed evaluation's other callers were returning      *)
(* failed in Acquire).                                                     *)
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
(* refreshes the deadline, which this model cannot show), Shutdown, the    *)
(* flight's 60 s limit on its waits (AcquireReturns shows it is not needed *)
(* while calls return and the callback finishes), and the speech engine,   *)
(* which speech/DeadSpeech.tla checks the same way.                        *)
(* Each flight is modelled per caller, so two callers here can stand for   *)
(* one flight or for two in a row.  A caller that joins another caller's   *)
(* flight shares its read, which may be older than the join.               *)
(* A request identity makes one call.  A caller whose call returned the    *)
(* fatal evaluation error calls Acquire once more; that second Acquire is  *)
(* followed as far as the handle it returns.                               *)
(*                                                                         *)
(* Run:  the commands are at the top of DeadEngine.cfg,                    *)
(* DeadEngineBase.cfg and DeadEngineLive.cfg                               *)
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
    retry,    \* retry[r]: r has the fatal evaluation error and acquired again
    \* @type: Int -> Str;
    tk,       \* tk[r]: the ticket r's flight holds (t)
    \* @type: Int -> Bool;
    ex,       \* ex[r]: the flight's last GetIfPresent found the entry
    \* @type: Int -> Bool;
    fbusy,    \* fbusy[r]: the flight's busy flag
    \* @type: Int -> Bool;
    ret,      \* ret[r]: the flight invalidated the entry this round (retiring)
    \* @type: Int -> Bool;
    rc        \* rc[r]: the flight's recheck ticker is armed

flVars == <<tk, ex, fbusy, ret, rc>>
poolVars == <<kstate, entry, evpc, apc, dead, retry, flVars>>
allVars == <<vars, poolVars>>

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
    /\ apc \in [Requests -> {"fast", "flight", "look", "act", "wait",
                             "deliver", "joined", "hit", "in", "out",
                             "refused", "gone", "error"}]
    /\ dead \in [Requests -> BOOLEAN]
    /\ retry \in [Requests -> BOOLEAN]
    /\ tk \in [Requests -> {"nil", "open", "inuse", "unload", "released"}]
    /\ ex \in [Requests -> BOOLEAN]
    /\ fbusy \in [Requests -> BOOLEAN]
    /\ ret \in [Requests -> BOOLEAN]
    /\ rc \in [Requests -> BOOLEAN]

Begin ==
    /\ Init
    /\ kstate = "ready"
    /\ entry = "cached"
    /\ evpc = "none"
    /\ apc = [r \in Requests |-> "fast"]
    /\ dead = [r \in Requests |-> FALSE]
    /\ retry = [r \in Requests |-> FALSE]
    /\ tk = [r \in Requests |-> "nil"]
    /\ ex = [r \in Requests |-> FALSE]
    /\ fbusy = [r \in Requests |-> FALSE]
    /\ ret = [r \in Requests |-> FALSE]
    /\ rc = [r \in Requests |-> FALSE]

\* terminate has closed admission with the evaluation error.  From here
\* beginSubmit refuses every run with that error; nothing reopens it.
EngineDead == ~accepting /\ engErr = "decode"

\* sdk/kronk/kronk.go: Ready is krn.state == modelReady and Model.Ready,
\* both under krn.shutdown.  sdk/pool/engine/acquire.go: handleReady calls
\* it.
HandleReady == kstate = "ready" /\ ModelReady

\* Kronk.activeStreams > 0: a call between acquireAdmission and
\* releaseAdmission, or a job that holds the count of a caller that left
\* (batchSeqEngine.run on ctx.Done, until job.complete).
Busy == \E r \in Requests : apc[r] = "in" \/ held[r]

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
    /\ UNCHANGED <<vars, kstate, entry, evpc, retry, flVars>>

\* The shared load, at the top of its loop: Pool.ticket snapshots the key's
\* ticket before the cache read.  The key has one from storeLoaded until
\* releaseTicket.
FlightTicket(r) ==
    /\ apc[r] = "flight"
    /\ apc' = [apc EXCEPT ![r] = "look"]
    /\ tk' = [tk EXCEPT ![r] = IF entry = "retired" THEN "nil" ELSE "open"]
    /\ UNCHANGED <<vars, kstate, entry, evpc, dead, retry, ex, fbusy, ret, rc>>

\* singleflight can also give r the answer of a flight that found the entry
\* ready before r joined: r goes to delivery without a read of its own.
\* The answer is always that of a flight's own read, never of another join.
FlightJoin(r) ==
    /\ apc[r] = "flight"
    /\ \E q \in Requests \ {r} : apc[q] = "deliver"
    /\ apc' = [apc EXCEPT ![r] = "joined"]
    /\ UNCHANGED <<vars, kstate, entry, evpc, dead, retry, flVars>>

\* GetIfPresent, then handleReady.  A ready entry ends the flight and goes
\* to delivery.
FlightLook(r) ==
    /\ apc[r] = "look"
    /\ IF entry = "cached" /\ HandleReady
       THEN /\ apc' = [apc EXCEPT ![r] = "deliver"]
            /\ tk' = [tk EXCEPT ![r] = "nil"]
            /\ fbusy' = [fbusy EXCEPT ![r] = FALSE]
            /\ rc' = [rc EXCEPT ![r] = FALSE]
            /\ UNCHANGED ex
       ELSE /\ apc' = [apc EXCEPT ![r] = "act"]
            /\ ex' = [ex EXCEPT ![r] = entry = "cached"]
            /\ UNCHANGED <<tk, fbusy, rc>>
    /\ UNCHANGED <<vars, kstate, entry, evpc, dead, retry, ret>>

\* retiring is exists, not busy and h.ActiveStreams() == 0.  A retiring
\* flight calls Pool.invalidate: the cache drops the entry, the callback
\* starts, and the flight holds the ticket of that eviction and stops its
\* recheck ticker.  invalidate on a key that has left the cache since the
\* read returns the ticket of the eviction in flight, or none once it is
\* released.  With no ticket the flight goes on to load a replacement.
\* Otherwise it arms the recheck when it is not retiring and the entry
\* exists (TTL is disabled here) and waits.
FlightAct(r) ==
    /\ apc[r] = "act"
    /\ LET retiring == ex[r] /\ ~fbusy[r] /\ ~Busy
           t == IF ~retiring THEN tk[r]
                ELSE IF entry = "retired" THEN "nil" ELSE "open"
       IN /\ IF retiring /\ entry = "cached"
             THEN entry' = "evicting" /\ evpc' = "read"
             ELSE UNCHANGED <<entry, evpc>>
          /\ IF t = "nil"
             THEN /\ apc' = [apc EXCEPT ![r] = "gone"]
                  /\ tk' = [tk EXCEPT ![r] = "nil"]
                  /\ ex' = [ex EXCEPT ![r] = FALSE]
                  /\ fbusy' = [fbusy EXCEPT ![r] = FALSE]
                  /\ ret' = [ret EXCEPT ![r] = FALSE]
                  /\ rc' = [rc EXCEPT ![r] = FALSE]
             ELSE /\ apc' = [apc EXCEPT ![r] = "wait"]
                  /\ tk' = [tk EXCEPT ![r] = t]
                  /\ ret' = [ret EXCEPT ![r] = retiring]
                  /\ rc' = [rc EXCEPT ![r] = ~retiring /\ (rc[r] \/ ex[r])]
                  /\ UNCHANGED <<ex, fbusy>>
    /\ UNCHANGED <<vars, kstate, dead, retry>>

\* The select.  A closed ticket sets busy for ErrModelInUse; a retiring
\* flight returns any other unload error ("acquire: retire closed handle").
\* The recheck tick clears busy.  Either way the loop starts over.
FlightWait(r) ==
    /\ apc[r] = "wait"
    /\ \/ /\ tk[r] \in {"inuse", "unload", "released"}
          /\ IF ret[r] /\ tk[r] = "unload"
             THEN /\ apc' = [apc EXCEPT ![r] = "error"]
                  /\ fbusy' = [fbusy EXCEPT ![r] = FALSE]
                  /\ rc' = [rc EXCEPT ![r] = FALSE]
                  /\ UNCHANGED tk
             ELSE /\ apc' = [apc EXCEPT ![r] = "flight"]
                  /\ fbusy' = [fbusy EXCEPT ![r] = tk[r] = "inuse"]
                  /\ tk' = [tk EXCEPT ![r] = "nil"]
                  /\ UNCHANGED rc
       \/ /\ rc[r]
          /\ apc' = [apc EXCEPT ![r] = "flight"]
          /\ fbusy' = [fbusy EXCEPT ![r] = FALSE]
          /\ tk' = [tk EXCEPT ![r] = "nil"]
          /\ UNCHANGED rc
    /\ ex' = [ex EXCEPT ![r] = FALSE]
    /\ ret' = [ret EXCEPT ![r] = FALSE]
    /\ UNCHANGED <<vars, kstate, entry, evpc, dead, retry>>

Flight(r) ==
    \/ FlightTicket(r) \/ FlightJoin(r) \/ FlightLook(r) \/ FlightAct(r)
    \/ FlightWait(r)

\* After the flight: GetEntryQuietly, then handleReady.  A miss retries the
\* flight; Go allows one retry and further attempts stand for new calls.
AcquireDeliver(r) ==
    /\ apc[r] \in {"deliver", "joined"}
    /\ IF entry = "cached" /\ HandleReady
       THEN Hit(r)
       ELSE apc' = [apc EXCEPT ![r] = "flight"] /\ UNCHANGED dead
    /\ UNCHANGED <<vars, kstate, entry, evpc, retry, flVars>>

-----------------------------------------------------------------------------
(* Kronk.Embeddings, Rerank or Decision on the handle Acquire returned. *)

\* acquireAdmission: one section of krn.shutdown.  A closed handle answers
\* ErrModelUnavailable.  It reads krn.state only, not Model.Ready.  A second
\* Acquire ends at the handle it returns.
Admit(r) ==
    /\ apc[r] = "hit"
    /\ ~retry[r]
    /\ apc' = [apc EXCEPT ![r] = IF kstate = "ready" THEN "in" ELSE "refused"]
    /\ UNCHANGED <<vars, kstate, entry, evpc, dead, retry, flVars>>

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
    /\ UNCHANGED <<vars, kstate, entry, evpc, dead, retry, flVars>>

\* The call returned the fatal evaluation error, which the caller has once
\* releaseAdmission has run, and the caller asks the pool for the same key
\* again.
Reacquire(r) ==
    /\ apc[r] = "out"
    /\ outcome[r] \in FatalResults
    /\ ~retry[r]
    /\ apc' = [apc EXCEPT ![r] = "fast"]
    /\ retry' = [retry EXCEPT ![r] = TRUE]
    /\ UNCHANGED <<vars, kstate, entry, evpc, dead, flVars>>

-----------------------------------------------------------------------------
(* Eviction of this entry. *)

\* restoreAfterFailedEviction and releaseTicket close the key's ticket
\* with the callback's answer.  Every flight that holds it sees that answer.
\* @type: (Str) => Int -> Str;
Closed(err) == [r \in Requests |-> IF tk[r] = "open" THEN err ELSE tk[r]]

\* Pool.Invalidate, InvalidateSync, idle expiry or evict-before-load: the
\* cache drops the entry and starts the callback.
Invalidate ==
    /\ entry = "cached"
    /\ entry' = "evicting"
    /\ evpc' = "read"
    /\ UNCHANGED <<vars, kstate, apc, dead, retry, flVars>>

\* eviction: active streams, or UnloadIfIdle returns (false, nil).
\* restoreAfterFailedEviction puts the entry back, closes the ticket with
\* ErrModelInUse and makes a new one.
EvictBusy ==
    /\ evpc = "read"
    /\ Busy
    /\ entry' = "cached"
    /\ evpc' = "none"
    /\ tk' = Closed("inuse")
    /\ UNCHANGED <<vars, kstate, apc, dead, retry, ex, fbusy, ret, rc>>

\* unload: idle under krn.shutdown, so state = modelUnloading.  A handle
\* whose earlier cleanup failed takes the same path.
EvictClose ==
    /\ evpc = "read"
    /\ ~Busy
    /\ kstate \in {"ready", "failed"}
    /\ kstate' = "unloading"
    /\ evpc' = "model"
    /\ UNCHANGED <<vars, entry, apc, dead, retry, flVars>>

\* unload calls Model.Unload.
EvictUnload ==
    /\ evpc = "model"
    /\ UnloadMark
    /\ evpc' = "wait"
    /\ UNCHANGED <<kstate, entry, apc, dead, retry, flVars>>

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
    /\ tk' = Closed("released")
    /\ UNCHANGED <<vars, apc, dead, retry, ex, fbusy, ret, rc>>

\* unload stores modelUnloadFailed; restoreAfterFailedEviction closes the
\* ticket with the unload error.
EvictFailed ==
    /\ evpc = "wait"
    /\ upc = "failed"
    /\ kstate' = "failed"
    /\ entry' = "cached"
    /\ evpc' = "none"
    /\ tk' = Closed("unload")
    /\ UNCHANGED <<vars, apc, dead, retry, ex, fbusy, ret, rc>>

\* processLoop: the engine goroutine of BatchSeq.tla.
Engine == EngineStep(Plans) /\ UNCHANGED poolVars

Step ==
    \/ \E r \in Requests :
          \/ AcquireFast(r) \/ Flight(r) \/ AcquireDeliver(r)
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

\* Issue 1349.  The flight fails with "retire closed handle" only for an
\* unload that failed; calls still active on the closed handle are not an
\* error of the next Acquire.
RetireFailsOnlyOnUnloadError ==
    \A r \in Requests : apc[r] = "error" => tk[r] = "unload"

\* A flight in its select can be woken: its ticket is closed, its recheck
\* ticker is armed, or the eviction that closes its ticket is in flight.
WaitCanWake ==
    \A r \in Requests :
        apc[r] = "wait" /\ tk[r] = "open" /\ ~rc[r] => entry = "evicting"

-----------------------------------------------------------------------------
(* Liveness.  Checked under LiveFair. *)

\* Code that has started keeps running: Acquire, admission, the call, the
\* engine and the eviction callback.  Invalidate, cancellation, a second
\* Acquire and the end of the callback's five seconds are up to the
\* environment.
LiveFair ==
    /\ \A r \in Requests :
          /\ WF_allVars(AcquireFast(r) \/ Flight(r) \/ AcquireDeliver(r))
          /\ WF_allVars(Admit(r) \/ Release(r))
          /\ WF_allVars(apc[r] = "in" /\ (Start(r) \/ CallStep(r))
                          /\ UNCHANGED poolVars)
    /\ WF_allVars(Engine)
    /\ WF_allVars(EvictBusy \/ EvictClose \/ EvictUnload \/ EvictDone
                    \/ EvictFailed)
    /\ WF_allVars(evpc = "wait" /\ UnloadStep /\ UNCHANGED poolVars)

LiveSpec == Begin /\ [][Step]_allVars /\ LiveFair

\* Every Acquire returns without the flight's 60 s limit: the handle, a
\* replacement load, or the error of a failed unload.  A flight that did
\* not start the eviction looks again when it fails, so an Invalidate from
\* outside before every look, each with an unload that times out, can keep
\* it going; the rule is for runs where those stop.
AcquireReturns ==
    <>[][~Invalidate]_allVars =>
        \A r \in Requests :
            apc[r] \in {"fast", "flight", "look", "act", "wait", "deliver",
                        "joined"}
                ~> apc[r] \in {"hit", "gone", "error"}
=============================================================================
