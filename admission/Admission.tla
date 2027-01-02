----------------------------- MODULE Admission -----------------------------
(***************************************************************************)
(* A model of one Kronk handle: admission of requests and unload.          *)
(* The code is sdk/kronk/admission.go, sdk/kronk/concurrency.go and        *)
(* Unload in sdk/kronk/kronk.go, plus the part of sdk/kronk/model that     *)
(* counts active streams (Model.chatStreaming, batchEngine.finishSlot and  *)
(* failJob, Model.Unload).  Manual section 20.5.3 states the rules; the    *)
(* invariants at the end of this file are those rules.                     *)
(*                                                                         *)
(* Each action is one step that the Go code performs without another       *)
(* goroutine being able to observe a half-way state (one mutex section,    *)
(* one atomic operation, one channel operation).  The comment on each      *)
(* action names the Go code it stands for.  When that code changes,        *)
(* change the action with it.                                              *)
(*                                                                         *)
(* Two shapes of request are modelled:                                     *)
(*   "sync"    nonStreaming: Chat, Embeddings, Rerank, Tokenize, Decision, *)
(*             Speech and the non-streaming Response.  The permit is       *)
(*             released by a defer when the call returns or panics.        *)
(*             BatchSeq models work the engine can still own after a      *)
(*             cancelled caller returns. It is outside this permit.       *)
(*             A cancelled Embeddings or Rerank job keeps one count of    *)
(*             Kronk.activeStreams until the engine answers it; here      *)
(*             that is a request that stays in "dec", its permit given    *)
(*             back and its count not yet.  batchseq/DeadEngine has the   *)
(*             job's count itself.                                        *)
(*   "stream"  startStream: ChatStreaming and ResponseStreaming. The       *)
(*             caller owns the permit until it hands off to the forwarder. *)
(*             Even on failure the forwarder drains the model's channel    *)
(*             before releasing admission and exposing EOF.                *)
(*                                                                         *)
(* Left out on purpose: what a request computes, the content and number    *)
(* of messages (a blocked send is a state, not a full buffer), wall-clock  *)
(* time (a timeout is an action that may happen at any moment it is        *)
(* armed), the model-level counter for sync requests (it is nested inside  *)
(* the permit), the batch engine's queue and slots, and a handle with no   *)
(* batch engine.  The model failure considered here is an interruption    *)
(* before the native context is freed, not an error reported after free.  *)
(* A request identity is not reused while the model still runs the stream  *)
(* of its previous use.                                                    *)
(*                                                                         *)
(* Run:  the command is at the top of Admission.cfg and AdmissionLive.cfg  *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS
    \* @type: Set(Str);
    Requests,        \* concurrent callers of one handle
    \* @type: Int;
    Capacity,        \* cap(krn.admissionCh)
    \* @type: Bool;
    AbandonCancels,  \* TRUE: a consumer that stops reading also cancels its context
    \* @type: Bool;
    StartCanPanic,   \* TRUE: admission logging or starting a stream may panic
    \* @type: Bool;
    ProcessCanPanic, \* TRUE: the forwarder may panic while processing a response
    \* @type: Bool;
    UnloadTimesOut   \* TRUE: the context given to Unload is certain to end

ASSUME /\ Capacity \in Nat \ {0}
       /\ AbandonCancels \in BOOLEAN
       /\ StartCanPanic \in BOOLEAN
       /\ ProcessCanPanic \in BOOLEAN
       /\ UnloadTimesOut \in BOOLEAN

VARIABLES
    \* @type: Int;
    permits,    \* len(krn.admissionCh)
    \* @type: Int;
    active,     \* Kronk.activeStreams
    \* @type: Int;
    mActive,    \* Model.activeStreams
    \* @type: Str;
    state,      \* Kronk.state, guarded by krn.shutdown
    \* @type: Bool;
    freed,      \* Model.Unload has freed the native context
    \* @type: Str;
    upc,        \* where Unload is
    \* @type: Bool;
    expired,    \* the context given to Unload is done
    \* @type: Str;
    ures,       \* what the last Unload returned
    \* @type: Str -> Str;
    pc,         \* pc[r]: where request r is
    \* @type: Str -> Str;
    shape,      \* shape[r]: "sync" or "stream"
    \* @type: Str -> Bool;
    cancelled,  \* cancelled[r]: the request's context is done
    \* @type: Str -> Bool;
    gone,       \* gone[r]: the consumer has stopped reading the stream
    \* @type: Str -> Bool;
    mstream     \* mstream[r]: the model runs a stream for r (counted in mActive)

vars == <<permits, active, mActive, state, freed, upc, expired, ures,
          pc, shape, cancelled, gone, mstream>>

handleVars == <<state, freed, upc, expired, ures>>

\* Requests that own a permit: admitted, and not yet at the receive in
\* releaseAdmission.  A stream that was returned to its caller is among them.
Holders == {r \in Requests : pc[r] \in {"check", "run", "stream", "blocked", "drain", "rel"}}

\* Requests between activeStreams.Add(1) and activeStreams.Add(-1).
Counted == Holders \cup {r \in Requests : pc[r] \in {"wait", "dec"}}

\* Requests for which code that uses the native context may be running.
NativeWork(r) == (shape[r] = "sync" /\ pc[r] = "run") \/ mstream[r]

TypeOK ==
    /\ permits \in 0..Capacity
    /\ active \in 0..Cardinality(Requests)
    /\ mActive \in 0..Cardinality(Requests)
    /\ state \in {"ready", "unloading", "failed", "unloaded"}
    /\ freed \in BOOLEAN
    /\ upc \in {"idle", "wait", "model"}
    /\ expired \in BOOLEAN
    /\ ures \in {"none", "ok", "already", "busy", "model"}
    /\ pc \in [Requests -> {"idle", "enter", "wait", "check", "run", "stream",
                            "blocked", "drain", "rel", "dec"}]
    /\ shape \in [Requests -> {"sync", "stream"}]
    /\ cancelled \in [Requests -> BOOLEAN]
    /\ gone \in [Requests -> BOOLEAN]
    /\ mstream \in [Requests -> BOOLEAN]

Init ==
    /\ permits = 0
    /\ active = 0
    /\ mActive = 0
    /\ state = "ready"
    /\ freed = FALSE
    /\ upc = "idle"
    /\ expired = FALSE
    /\ ures = "none"
    /\ pc = [r \in Requests |-> "idle"]
    /\ shape = [r \in Requests |-> "sync"]
    /\ cancelled = [r \in Requests |-> FALSE]
    /\ gone = [r \in Requests |-> FALSE]
    /\ mstream = [r \in Requests |-> FALSE]

-----------------------------------------------------------------------------
\* Request r is over: it is idle again.  Its context stays in the model for
\* as long as the model's stream, which reads the same context, is running.
Leave(r) ==
    /\ pc' = [pc EXCEPT ![r] = "idle"]
    /\ gone' = [gone EXCEPT ![r] = FALSE]
    /\ cancelled' = [cancelled EXCEPT ![r] = mstream[r] /\ @]

\* A caller invokes an operation and reaches krn.shutdown.Lock in
\* acquireAdmission.
Call(r, s) ==
    /\ pc[r] = "idle"
    /\ ~mstream[r]
    /\ shape' = [shape EXCEPT ![r] = s]
    /\ pc' = [pc EXCEPT ![r] = "enter"]
    /\ UNCHANGED <<permits, active, mActive, handleVars, cancelled, gone, mstream>>

\* acquireAdmission can take the mutex during drain.Wait. It rejects new
\* requests then, even if the wait will eventually time out and reopen.
Enter(r) ==
    /\ pc[r] = "enter"
    /\ IF state # "ready"
       THEN Leave(r) /\ UNCHANGED active
       ELSE /\ active' = active + 1
            /\ pc' = [pc EXCEPT ![r] = "wait"]
            /\ UNCHANGED <<cancelled, gone>>
    /\ UNCHANGED <<permits, mActive, handleVars, shape, mstream>>

\* The send may win the select even when admissionCtx.Done() is ready.
TakePermit(r) ==
    /\ pc[r] = "wait"
    /\ permits < Capacity
    /\ permits' = permits + 1
    /\ pc' = [pc EXCEPT ![r] = "check"]
    /\ UNCHANGED <<active, mActive, handleVars, shape, cancelled, gone, mstream>>

\* Recheck admissionCtx.Err() after the send. The admission timer may fire
\* independently of caller cancellation, in which case we also release.
Admit(r) ==
    /\ pc[r] = "check"
    /\ \/ /\ ~cancelled[r]
          /\ pc' = [pc EXCEPT ![r] = "run"]
       \/ pc' = [pc EXCEPT ![r] = "rel"]
    /\ UNCHANGED <<permits, active, mActive, handleVars, shape, cancelled, gone, mstream>>

\* acquireAdmission, the select: <-admissionCtx.Done() because the caller's
\* context is done, then activeStreams.Add(-1).
WaitCancel(r) ==
    /\ pc[r] = "wait"
    /\ cancelled[r]
    /\ active' = active - 1
    /\ Leave(r)
    /\ UNCHANGED <<permits, mActive, handleVars, shape, mstream>>

\* acquireAdmission, the select: <-admissionCtx.Done() because the admission
\* timeout fired (ErrAdmissionTimeout), then activeStreams.Add(-1).
WaitTimeout(r) ==
    /\ pc[r] = "wait"
    /\ active' = active - 1
    /\ Leave(r)
    /\ UNCHANGED <<permits, mActive, handleVars, shape, mstream>>

\* nonStreaming: f(mdl) returns a result or an error, or panics.  The
\* deferred releaseAdmission runs in all three cases.
SyncReturn(r) ==
    /\ pc[r] = "run"
    /\ shape[r] = "sync"
    /\ pc' = [pc EXCEPT ![r] = "rel"]
    /\ UNCHANGED <<permits, active, mActive, handleVars, shape, cancelled, gone, mstream>>

\* startStream: only a non-nil stream hands the permit to the forwarder.
\* Before handoff, chatStreaming unwinds its own active count on failure.
StreamStart(r) ==
    /\ pc[r] = "run"
    /\ shape[r] = "stream"
    /\ \/ /\ mstream' = [mstream EXCEPT ![r] = TRUE]
          /\ mActive' = mActive + 1
          /\ pc' = [pc EXCEPT ![r] = "stream"]
       \/ /\ pc' = [pc EXCEPT ![r] = "rel"]
          /\ UNCHANGED <<mActive, mstream>>
    /\ UNCHANGED <<permits, active, handleVars, shape, cancelled, gone>>

\* Both acquireAdmission's completion logger and startStream have a defer
\* for panics before the next owner can take responsibility for release.
StartupPanic(r) ==
    /\ StartCanPanic
    /\ pc[r] = "check" \/ (pc[r] = "run" /\ shape[r] = "stream")
    /\ pc' = [pc EXCEPT ![r] = "rel"]
    /\ UNCHANGED <<permits, active, mActive, handleVars, shape, cancelled, gone, mstream>>

\* The model ends its stream: Model.activeStreams.Add(-1) and close of the
\* model's channel, in batchEngine.finishSlot (completeSlot), failJob, or the
\* deferred function in Model.chatStreaming when submit failed.  It happens
\* when generation ends, when the batch loop sees the context done, or when
\* drainSlots runs.
ModelFinish(r) ==
    /\ mstream[r]
    /\ mstream' = [mstream EXCEPT ![r] = FALSE]
    /\ mActive' = mActive - 1
    /\ cancelled' = [cancelled EXCEPT ![r] = pc[r] # "idle" /\ @]
    /\ UNCHANGED <<permits, active, handleVars, pc, shape, gone>>

\* Closing admission does not stop the batch loop. While a consumer blocks
\* delivery the producer may need cancellation or a reader to finish.
Draining(r) == cancelled[r] \/ pc[r] \in {"stream", "drain"}

\* The forwarding goroutine: range over the model's channel ends because the
\* model closed it.
WrapperDone(r) ==
    /\ pc[r] \in {"stream", "drain"}
    /\ ~mstream[r]
    /\ pc' = [pc EXCEPT ![r] = "rel"]
    /\ UNCHANGED <<permits, active, mActive, handleVars, shape, cancelled, gone, mstream>>

\* The forwarding goroutine: sendMessage has a message in hand, nobody reads
\* and the caller's channel is full.
WrapperBlock(r) ==
    /\ pc[r] = "stream"
    /\ gone[r]
    /\ pc' = [pc EXCEPT ![r] = "blocked"]
    /\ UNCHANGED <<permits, active, mActive, handleVars, shape, cancelled, gone, mstream>>

\* On error or recovered panic, startStream drains source to EOF. The final
\* error send has a bounded wait, so it cannot strand the permit.
WrapperCancel(r) ==
    /\ pc[r] \in {"stream", "blocked"}
    /\ cancelled[r]
    /\ pc' = [pc EXCEPT ![r] = "drain"]
    /\ UNCHANGED <<permits, active, mActive, handleVars, shape, cancelled, gone, mstream>>

WrapperPanic(r) ==
    /\ ProcessCanPanic
    /\ pc[r] = "stream"
    /\ pc' = [pc EXCEPT ![r] = "drain"]
    /\ UNCHANGED <<permits, active, mActive, handleVars, shape, cancelled, gone, mstream>>

\* releaseAdmission: <-krn.admissionCh.
Release(r) ==
    /\ pc[r] = "rel"
    /\ permits' = permits - 1
    /\ pc' = [pc EXCEPT ![r] = "dec"]
    /\ UNCHANGED <<active, mActive, handleVars, shape, cancelled, gone, mstream>>

\* releaseAdmission: activeStreams.Add(-1).  For a stream, close(ch) follows.
CountDown(r) ==
    /\ pc[r] = "dec"
    /\ active' = active - 1
    /\ Leave(r)
    /\ UNCHANGED <<permits, mActive, handleVars, shape, mstream>>

-----------------------------------------------------------------------------
\* The environment: the request's context is cancelled or passes its deadline.
Cancel(r) ==
    /\ pc[r] # "idle"
    /\ ~cancelled[r]
    /\ cancelled' = [cancelled EXCEPT ![r] = TRUE]
    /\ UNCHANGED <<permits, active, mActive, handleVars, pc, shape, gone, mstream>>

\* The environment: the consumer stops reading the stream it was given.
\* 20.5.3: "A consumer that stops reading must signal cancellation"; with
\* AbandonCancels it does.
Abandon(r) ==
    /\ pc[r] = "stream"
    /\ ~gone[r]
    /\ gone' = [gone EXCEPT ![r] = TRUE]
    /\ cancelled' = [cancelled EXCEPT ![r] = AbandonCancels \/ @]
    /\ UNCHANGED <<permits, active, mActive, handleVars, pc, shape, mstream>>

-----------------------------------------------------------------------------
\* Kronk.unload closes admission under shutdown, then unlocks before waiting.
\* UnloadIfIdle takes this same path at zero; its busy return changes nothing.
\* At zero drain.Wait skips the timer, including on a retry after failure.
UnloadBegin ==
    /\ IF state \in {"unloading", "unloaded"}
       THEN ures' = "already" /\ UNCHANGED <<state, upc, expired>>
       ELSE /\ state' = "unloading"
            /\ upc' = IF active = 0 THEN "model" ELSE "wait"
            /\ expired' = FALSE
            /\ ures' = "none"
    /\ UNCHANGED <<permits, active, mActive, freed, pc, shape, cancelled,
                   gone, mstream>>

\* The environment: the context given to Unload is done.  Unload adds a five
\* second timeout when the caller gave no deadline.  Fair only with
\* UnloadTimesOut.
UnloadDeadline ==
    /\ upc # "idle"
    /\ ~expired
    /\ expired' = TRUE
    /\ UNCHANGED <<permits, active, mActive, state, freed, upc, ures, pc, shape,
                   cancelled, gone, mstream>>

\* The drain timer sees zero. Only now can model cleanup start.
UnloadDrained ==
    /\ upc = "wait"
    /\ active = 0
    /\ upc' = "model"
    /\ UNCHANGED <<permits, active, mActive, state, freed, expired, ures, pc, shape,
                   cancelled, gone, mstream>>

\* The deadline can win even if the last request left between polls.
UnloadBusy ==
    /\ upc = "wait"
    /\ expired
    /\ state' = "ready"
    /\ upc' = "idle"
    /\ ures' = "busy"
    /\ UNCHANGED <<permits, active, mActive, freed, expired, pc, shape,
                   cancelled, gone, mstream>>

\* Model.Unload: batchEngine.stop returned, the loop over Model.activeStreams
\* saw zero, and the native context was freed. Kronk records the result
\* under krn.shutdown. Until then requests and duplicate unloads are refused.
UnloadFree ==
    /\ upc = "model"
    /\ mActive = 0
    /\ freed' = TRUE
    /\ state' = "unloaded"
    /\ upc' = "idle"
    /\ ures' = "ok"
    /\ UNCHANGED <<permits, active, mActive, expired, pc, shape, cancelled,
                   gone, mstream>>

\* Model.Unload: <-ctx.Done() in batchEngine.stop (which waits for the batch
\* loop to exit even when it is idle) or in the loop over
\* Model.activeStreams. Model.unloaded stays true. Kronk records
\* modelUnloadFailed under krn.shutdown without reopening admission.
UnloadModelTimeout ==
    /\ upc = "model"
    /\ expired
    /\ state' = "failed"
    /\ upc' = "idle"
    /\ ures' = "model"
    /\ UNCHANGED <<permits, active, mActive, freed, expired, pc, shape,
                   cancelled, gone, mstream>>

-----------------------------------------------------------------------------
\* Steps of a request that are certain to be taken once they can be.
RequestStep(r) ==
    \/ Enter(r) \/ TakePermit(r) \/ Admit(r) \/ WaitCancel(r) \/ WaitTimeout(r)
    \/ SyncReturn(r) \/ StreamStart(r)
    \/ WrapperDone(r) \/ WrapperCancel(r)
    \/ Release(r) \/ CountDown(r)

UnloadStep == UnloadDrained \/ UnloadBusy \/ UnloadFree \/ UnloadModelTimeout

Next ==
    \/ \E r \in Requests :
          \/ \E s \in {"sync", "stream"} : Call(r, s)
          \/ RequestStep(r)
          \/ ModelFinish(r)
          \/ StartupPanic(r) \/ WrapperBlock(r) \/ WrapperPanic(r)
          \/ Cancel(r) \/ Abandon(r)
    \/ UnloadBegin
    \/ UnloadDeadline
    \/ UnloadStep

\* Code that has started keeps running, and timers that are armed fire.  New
\* requests, cancellation, a consumer that stops reading and the start of
\* Unload are up to the environment and may never happen.
Fairness ==
    /\ \A r \in Requests : WF_vars(RequestStep(r))
    /\ \A r \in Requests : WF_vars(Draining(r) /\ ModelFinish(r))
    /\ WF_vars(UnloadStep)
    \* Unload's context always has a deadline (Unload adds five seconds when
    \* it has none), but the caller may choose one that is far away.
    /\ UnloadTimesOut => WF_vars(UnloadDeadline)

Spec == Init /\ [][Next]_vars /\ Fairness

-----------------------------------------------------------------------------
(* Safety.  Each of these must hold in every reachable state. *)

\* Admission never lets in more operations than the handle's capacity.
CapacityRespected == Cardinality(Holders) <= Capacity

\* 20.5.3: "A permit lasts through the return of a synchronous operation or
\* terminal cleanup of a stream.  Returning a stream to the caller does not
\* release capacity."  And: "Release each owned permit ... exactly once,
\* including early errors."  The permits taken are exactly those of the
\* requests that own one; a permit that nobody will give back, or one given
\* back twice, makes the two differ.
PermitsMatchHolders == permits = Cardinality(Holders)

\* 20.5.3: "Track active use across the operation" and "Release each owned
\* ... counter ... exactly once".
CounterMatchesCounted == active = Cardinality(Counted)

\* Model.activeStreams counts exactly the streams the model is running.
ModelCounterMatches == mActive = Cardinality({r \in Requests : mstream[r]})

\* 20.5.3: "Release each owned permit, counter ... exactly once, including
\* early errors."  When every request has returned to its caller, by any
\* path, nothing is held.
QuiescentClean ==
    (\A r \in Requests : pc[r] \in {"idle", "enter"})
    => permits = 0 /\ active = 0

\* Previously counted requests may finish during drain.Wait. The barrier
\* for zero outstanding work is entry into Model.Unload, not the earlier
\* closing of admission. Check both boundaries independently.
CleanupStarted == upc = "model" \/ state \in {"failed", "unloaded"}
NoRequestAfterMarked == CleanupStarted => Counted = {} /\ permits = 0
NoNewEntryStep == state # "ready" => Counted' \subseteq Counted
NoNewEntry == [][NoNewEntryStep]_vars
CancellationWinsStep ==
    \A r \in Requests : pc[r] = "check" /\ cancelled[r] => pc'[r] # "run"
CancellationWins == [][CancellationWinsStep]_vars

\* A timeout waiting for requests leaves the handle open; a timeout during
\* cleanup must not reopen it. A second Unload cannot take over cleanup
\* or start it again after success.
ShutdownConsistent ==
    /\ ures = "busy" /\ upc = "idle" => state = "ready"
    /\ ures = "model" => state # "ready"
    /\ (upc # "idle") <=> (state = "unloading")
    /\ freed <=> (state = "unloaded")
    /\ freed => upc = "idle"

\* 20.5.3: "eviction cannot destroy a context that is still in use."
NoUseAfterFree == freed => \A r \in Requests : ~NativeWork(r)

\* While its context is not cancelled, a request's native work is covered by
\* its permit.
PermitCoversLiveWork ==
    \A r \in Requests : NativeWork(r) /\ ~cancelled[r] => r \in Holders

\* An Unload that reports success has freed the native context.
UnloadOkMeansFreed == ures = "ok" => freed

-----------------------------------------------------------------------------
\* Even cancelled streams must hold their permit until model EOF.
PermitCoversNativeWork == \A r \in Requests : NativeWork(r) => r \in Holders

NoWorkAfterMarked == CleanupStarted => \A r \in Requests : ~NativeWork(r)

\* A failed unload may leave admission closed. If the native context is
\* still live, the next Unload must be able to start cleanup again (#1302).
CanRetryUnload ==
    state # "ready" /\ ~freed /\ upc = "idle" => ENABLED (UnloadBegin /\ upc' # "idle")

-----------------------------------------------------------------------------
(* Liveness.  Checked under Fairness. *)

\* A request waiting for the lock or for a permit is admitted, refused,
\* cancelled or timed out.
EntryEnds == \A r \in Requests : pc[r] = "enter" ~> pc[r] # "enter"

\* Enter no longer needs an unload deadline to acquire the shutdown lock.
CancelledEntryEnds ==
    \A r \in Requests : (pc[r] = "enter" /\ cancelled[r]) ~> pc[r] # "enter"

WaitEnds == \A r \in Requests : pc[r] = "wait" ~> pc[r] # "wait"

\* 20.5.3: "A consumer that stops reading must signal cancellation so a
\* blocked send cannot strand the operation."  Needs AbandonCancels = TRUE:
\* without the signal the forwarding goroutine keeps its permit until the
\* context ends for another reason.
AbandonedStreamEnds == \A r \in Requests : gone[r] ~> pc[r] = "idle"

\* Every request ends, and so does every stream the model runs.
\* Needs AbandonCancels = TRUE.
RequestEnds == \A r \in Requests : pc[r] # "idle" ~> pc[r] = "idle"
ModelStreamEnds == \A r \in Requests : mstream[r] ~> ~mstream[r]

\* Unload returns, with success or an error.
UnloadEnds == upc # "idle" ~> upc = "idle"
=============================================================================
