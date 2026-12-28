------------------------------- MODULE Speech -------------------------------
(***************************************************************************)
(* A model of the speech runtime of one model handle: the engine in        *)
(* sdk/kronk/model/speech_engine.go (speechEngine.run, processLoop, step,  *)
(* finish, shutdown, stoppedErr, stop, free), its caller Model.Speech in   *)
(* speech.go (beginActiveOperation and endActiveOperation around run) and  *)
(* the speech part of Model.Unload in model.go (m.speech.stop(ctx);       *)
(* drain.Wait for activeStreams with admission still closed; then          *)
(* m.speech.free()).  Kronk.Speech (sdk/kronk/speech.go) holds an          *)
(* admission permit around Model.Speech through nonStreaming, so the       *)
(* permit is given back when run returns; Admission.tla covers the permit. *)
(* Manual section 20.5.3 states the rules for cancellation, release and    *)
(* shutdown; the invariants at the end of this file are those rules.       *)
(*                                                                         *)
(* Each action is one step that the Go code performs without another       *)
(* goroutine being able to observe a half-way state (one mutex section,    *)
(* one atomic operation, one channel operation).  The comment on each      *)
(* action names the Go code it stands for.  When that code changes,        *)
(* change the action with it.                                              *)
(*                                                                         *)
(* The protocol in one paragraph.  run puts its job on requestQ and waits  *)
(* on the job's resultCh (capacity one).  The engine goroutine owns every  *)
(* native call.  Whoever claims job.claimed first owns the job: when the   *)
(* caller's context ends it tries to claim its job, and if it wins it      *)
(* returns at once (the job was never started and never will be); if it    *)
(* loses, the loop owns the job and the caller waits for the result with   *)
(* no other way out.  The loop claims each job when it takes it off the    *)
(* queue and drops a job the caller has claimed.  run does not look at     *)
(* doneCh, so every job the loop owns must be answered on every path.      *)
(*                                                                         *)
(* Places where more than one Go statement is one step, and why that is   *)
(* safe:                                                                   *)
(*   - The receive from requestQ and the loop's CompareAndSwap on          *)
(*     job.claimed.  Nobody else receives from requestQ, and a caller's    *)
(*     claim between the two is the same as one just before both.          *)
(*   - The select that picks ctx.Done in run and the caller's              *)
(*     CompareAndSwap.  A loop step between the two is the same as one     *)
(*     before both: the caller then loses the claim, or finds the result.  *)
(*   - finish: the native Reset, the bitmap free and the send.  Only the   *)
(*     engine goroutine can see the slot, and the caller waits for the     *)
(*     send.  A failed Reset calls shutdown inside the same step.          *)
(*   - The stop branch of processLoop: submitWG.Wait returns, every slot  *)
(*     job is finished, the queue is drained and doneCh is closed.  With   *)
(*     accepting false and no submitter left nothing can reach the queue.  *)
(*   - Model.Speech before run: the input checks are local, and            *)
(*     adapter.Validate is pure Go that reads m.speech; it is part of the  *)
(*     first step of run.                                                  *)
(* A step of a slot (speechEngine.step: prepare and execution.Step) is     *)
(* two actions, Check (which starts it) and StepEnd, so that cancellation, *)
(* stop and the caller's claim can fall inside the native call.           *)
(* SpeechOutput.tla also splits output read from fatal shutdown.           *)
(*                                                                         *)
(* Left out on purpose: audio, voices, the adapters and what a step        *)
(* computes (a step either needs another round, finishes, fails, or fails  *)
(* fatally); the number of rounds a job takes (at most MaxSteps extra      *)
(* rounds, standing in for the frame limit); the per-slot voice bitmap,    *)
(* which only the engine goroutine allocates and frees; wall-clock time    *)
(* (the end of the context given to Unload is an action that may happen    *)
(* whenever Unload waits); initSpeechRuntime and its error path; metrics   *)
(* and spans; the rest of Model.Unload (other runtimes, draft, contexts),  *)
(* which runs after m.speech.free here; and the Kronk permit and           *)
(* Kronk.Unload, which Admission.tla covers.  A caller identity is used    *)
(* once.                                                                   *)
(*                                                                         *)
(* Latency, not a rule: a cancelled caller whose job the loop has claimed *)
(* waits until the native call in progress returns (prepare or one         *)
(* execution.Step); stop waits for the same, unless its context ends       *)
(* first.  Kronk.Speech documents this ("Cancellation may wait for an      *)
(* in-flight native call").                                                *)
(*                                                                         *)
(* Run:  the command is at the top of Speech.cfg and SpeechLive.cfg        *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
    \* @type: Set(Str);
    Callers,           \* concurrent callers of Model.Speech
    \* @type: Int;
    NSlots,            \* len(speechEngine.slots): NSeqMax
    \* @type: Int;
    QueueCap,          \* cap(speechEngine.requestQ)
    \* @type: Int;
    MaxSteps,          \* extra rounds a job may need before it is done
    \* @type: Int;
    MaxCancels,        \* how many callers' contexts may end in one run
    \* @type: Bool;
    StepCanFail,       \* TRUE: a step may end its job with an error
    \* @type: Bool;
    FatalCanHappen,    \* TRUE: a step may report a fatal error (shutdown)
    \* @type: Bool;
    ResetCanFail,      \* TRUE: execution.Reset in finish may fail (shutdown)
    \* @type: Bool;
    UnloadCanTimeOut,  \* TRUE: the context given to Model.Unload may end while it waits
    \* @type: Str;
    NoJob

ASSUME /\ NSlots \in Nat \ {0}
       /\ QueueCap \in Nat \ {0}
       /\ MaxSteps \in Nat
       /\ MaxCancels \in Nat
       /\ StepCanFail \in BOOLEAN
       /\ FatalCanHappen \in BOOLEAN
       /\ ResetCanFail \in BOOLEAN
       /\ UnloadCanTimeOut \in BOOLEAN
       /\ NoJob \notin Callers

VARIABLES
    \* @type: Str -> Str;
    pc,          \* pc[c]: where caller c is
    \* @type: Str -> Bool;
    cancelled,   \* cancelled[c]: c's context is done
    \* @type: Str -> Str;
    how,         \* how[c]: why run returned
    \* @type: Int;
    streams,     \* Model.activeStreams
    \* @type: Str -> Str;
    claimer,     \* claimer[c]: who won job.claimed: "none", "caller", "loop"
    \* @type: Str -> Int;
    sends,       \* sends[c]: values sent on c's resultCh
    \* @type: Str -> Bool;
    started,     \* started[c]: native work for c's job has begun
    \* @type: Str -> Int;
    steps,       \* steps[c]: rounds c's job has taken
    \* @type: Bool;
    accepting,   \* speechEngine.accepting; stopCh is closed when FALSE
    \* @type: Str;
    stopErr,     \* speechEngine.stopErr
    \* @type: Int;
    submitters,  \* speechEngine.submitWG
    \* @type: Seq(Str);
    queue,       \* speechEngine.requestQ
    \* @type: Str;
    epc,         \* where processLoop is; "exited" also means doneCh is closed
    \* @type: Int;
    cur,         \* the slot processLoop is looking at
    \* @type: Bool;
    act,         \* processLoop's local active
    \* @type: Int -> Str;
    slotJob,     \* slotJob[k]: slots[k].job
    \* @type: Bool;
    unloaded,    \* Model.unloaded
    \* @type: Str;
    upc,         \* where Model.Unload is
    \* @type: Bool;
    freed        \* speechEngine.free has run and m.speech is nil

callVars   == <<pc, cancelled, how, streams>>
jobVars    == <<claimer, sends, started, steps>>
admVars    == <<accepting, stopErr, submitters, queue>>
loopVars   == <<epc, cur, act, slotJob>>
unloadVars == <<unloaded, upc, freed>>

vars == <<callVars, jobVars, admVars, loopVars, unloadVars>>

Slots == 1..NSlots

\* @type: (Seq(Str)) => Set(Str);
Range(s) == {s[i] : i \in DOMAIN s}

SlotJobs == {slotJob[k] : k \in Slots} \ {NoJob}

\* Where run is, from its first look at ctx.Err() to its return.  These
\* states read m.speech.
InRun == {"chk", "lock", "enq", "wgOk", "wgErr", "wait", "waitRes"}

\* Where a caller is counted in Model.activeStreams.
Counted == {"opChk", "ret"} \cup InRun

\* Where a caller's job may be on the queue or in a slot.
Enqueued == {"wgOk", "wait", "waitRes"}

\* Apalache checks a finite set of queues instead of the infinite Seq.
StateTypes ==
    /\ pc \in [Callers -> {"idle", "opAdd", "opChk", "ret", "done"} \cup InRun]
    /\ cancelled \in [Callers -> BOOLEAN]
    /\ how \in [Callers -> {"none", "result", "cancel", "stopped", "unloading"}]
    /\ streams \in Nat
    /\ claimer \in [Callers -> {"none", "caller", "loop"}]
    /\ sends \in [Callers -> Nat]
    /\ started \in [Callers -> BOOLEAN]
    /\ steps \in [Callers -> 0..MaxSteps]
    /\ accepting \in BOOLEAN
    /\ stopErr \in {"none", "stopped", "fatal", "reset"}
    /\ submitters \in Nat
    /\ epc \in {"top", "visit", "check", "native", "idle", "wg", "exited"}
    /\ cur \in Slots
    /\ act \in BOOLEAN
    /\ slotJob \in [Slots -> Callers \cup {NoJob}]
    /\ unloaded \in BOOLEAN
    /\ upc \in {"idle", "stop", "stopWait", "streams", "free", "failed", "done"}
    /\ freed \in BOOLEAN

TypeOK == StateTypes /\ queue \in Seq(Callers) /\ Len(queue) <= QueueCap

Init ==
    /\ pc = [c \in Callers |-> "idle"]
    /\ cancelled = [c \in Callers |-> FALSE]
    /\ how = [c \in Callers |-> "none"]
    /\ streams = 0
    /\ claimer = [c \in Callers |-> "none"]
    /\ sends = [c \in Callers |-> 0]
    /\ started = [c \in Callers |-> FALSE]
    /\ steps = [c \in Callers |-> 0]
    /\ accepting = TRUE
    /\ stopErr = "none"
    /\ submitters = 0
    /\ queue = <<>>
    /\ epc = "top"
    /\ cur = 1
    /\ act = FALSE
    /\ slotJob = [k \in Slots |-> NoJob]
    /\ unloaded = FALSE
    /\ upc = "idle"
    /\ freed = FALSE

\* speechEngine.shutdown: one section of submitMu.  Only the first call has
\* an effect.  cause = "none" means no call.
Shutdown(cause) ==
    IF cause # "none" /\ accepting
    THEN accepting' = FALSE /\ stopErr' = cause
    ELSE UNCHANGED <<accepting, stopErr>>

-----------------------------------------------------------------------------
(* The caller: Model.Speech and speechEngine.run. *)

\* run returned; why.
Return(c, why) ==
    /\ how' = [how EXCEPT ![c] = why]
    /\ pc' = [pc EXCEPT ![c] = "ret"]

\* beginActiveOperation, first look at Model.unloaded.
Start(c) ==
    /\ pc[c] = "idle"
    /\ IF unloaded
       THEN /\ pc' = [pc EXCEPT ![c] = "done"]
            /\ how' = [how EXCEPT ![c] = "unloading"]
       ELSE /\ pc' = [pc EXCEPT ![c] = "opAdd"]
            /\ UNCHANGED how
    /\ UNCHANGED <<cancelled, streams, jobVars, admVars, loopVars, unloadVars>>

\* beginActiveOperation: activeStreams.Add(1).
OpAdd(c) ==
    /\ pc[c] = "opAdd"
    /\ streams' = streams + 1
    /\ pc' = [pc EXCEPT ![c] = "opChk"]
    /\ UNCHANGED <<cancelled, how, jobVars, admVars, loopVars, unloadVars>>

\* beginActiveOperation, second look at Model.unloaded.
OpChk(c) ==
    /\ pc[c] = "opChk"
    /\ IF unloaded
       THEN /\ streams' = streams - 1
            /\ pc' = [pc EXCEPT ![c] = "done"]
            /\ how' = [how EXCEPT ![c] = "unloading"]
       ELSE /\ pc' = [pc EXCEPT ![c] = "chk"]
            /\ UNCHANGED <<streams, how>>
    /\ UNCHANGED <<cancelled, jobVars, admVars, loopVars, unloadVars>>

\* m.speech.adapter.Validate, then run: the first look at ctx.Err().
RunCheck(c) ==
    /\ pc[c] = "chk"
    /\ IF cancelled[c]
       THEN Return(c, "cancel")
       ELSE pc' = [pc EXCEPT ![c] = "lock"] /\ UNCHANGED how
    /\ UNCHANGED <<cancelled, streams, jobVars, admVars, loopVars, unloadVars>>

\* run: one section of submitMu.  Refused with stopErr, or submitWG.Add(1).
RunAdmit(c) ==
    /\ pc[c] = "lock"
    /\ IF accepting
       THEN /\ submitters' = submitters + 1
            /\ pc' = [pc EXCEPT ![c] = "enq"]
            /\ UNCHANGED how
       ELSE /\ Return(c, "stopped")
            /\ UNCHANGED submitters
    /\ UNCHANGED <<cancelled, streams, jobVars, accepting, stopErr, queue,
                   loopVars, unloadVars>>

\* run: the select over requestQ <- job, ctx.Done and stopCh.
RunEnqueue(c) ==
    /\ pc[c] = "enq"
    /\ \/ /\ Len(queue) < QueueCap
          /\ queue' = Append(queue, c)
          /\ pc' = [pc EXCEPT ![c] = "wgOk"]
          /\ UNCHANGED how
       \/ /\ cancelled[c]
          /\ how' = [how EXCEPT ![c] = "cancel"]
          /\ pc' = [pc EXCEPT ![c] = "wgErr"]
          /\ UNCHANGED queue
       \/ /\ ~accepting
          /\ how' = [how EXCEPT ![c] = "stopped"]
          /\ pc' = [pc EXCEPT ![c] = "wgErr"]
          /\ UNCHANGED queue
    /\ UNCHANGED <<cancelled, streams, jobVars, accepting, stopErr, submitters,
                   loopVars, unloadVars>>

\* run: submitWG.Done, then return the error if the select gave one.
RunSubmitDone(c) ==
    /\ pc[c] \in {"wgOk", "wgErr"}
    /\ submitters' = submitters - 1
    /\ pc' = [pc EXCEPT ![c] = IF pc[c] = "wgOk" THEN "wait" ELSE "ret"]
    /\ UNCHANGED <<cancelled, how, streams, jobVars, accepting, stopErr, queue,
                   loopVars, unloadVars>>

\* run checks ctx.Err() after either receive. Collapse that last check into
\* the receive: only this caller can see the result, and cancellation can
\* happen before or after that check. It cannot change StepResult.Fatal.
ReturnResult(c) == Return(c, IF cancelled[c] THEN "cancel" ELSE "result")

\* run: the select over job.resultCh and ctx.Done.  On ctx.Done the caller
\* tries job.claimed.CompareAndSwap(false, true): if it wins it returns
\* ctx.Err(); if it loses it waits on resultCh alone.
RunWait(c) ==
    /\ pc[c] = "wait"
    /\ \/ /\ sends[c] > 0
          /\ ReturnResult(c)
          /\ UNCHANGED claimer
       \/ /\ cancelled[c]
          /\ claimer[c] = "none"
          /\ claimer' = [claimer EXCEPT ![c] = "caller"]
          /\ Return(c, "cancel")
       \/ /\ cancelled[c]
          /\ claimer[c] # "none"
          /\ pc' = [pc EXCEPT ![c] = "waitRes"]
          /\ UNCHANGED <<claimer, how>>
    /\ UNCHANGED <<cancelled, streams, sends, started, steps, admVars,
                   loopVars, unloadVars>>

\* run: result = <-job.resultCh, after the caller lost the claim.
RunWaitResult(c) ==
    /\ pc[c] = "waitRes"
    /\ sends[c] > 0
    /\ ReturnResult(c)
    /\ UNCHANGED <<cancelled, streams, jobVars, admVars, loopVars, unloadVars>>

\* The deferred endActiveOperation.  The Kronk permit goes back right after.
End(c) ==
    /\ pc[c] = "ret"
    /\ streams' = streams - 1
    /\ pc' = [pc EXCEPT ![c] = "done"]
    /\ UNCHANGED <<cancelled, how, jobVars, admVars, loopVars, unloadVars>>

\* The caller's context ends, at any moment of the call.
Cancel(c) ==
    /\ pc[c] \notin {"idle", "done"}
    /\ ~cancelled[c]
    /\ Cardinality({x \in Callers : cancelled[x]}) < MaxCancels
    /\ cancelled' = [cancelled EXCEPT ![c] = TRUE]
    /\ UNCHANGED <<pc, how, streams, jobVars, admVars, loopVars, unloadVars>>

-----------------------------------------------------------------------------
(* The engine goroutine: speechEngine.processLoop. *)

\* Move to the next slot; after the last one, go round again if anything
\* was active, else block in the idle select.
Advance(a) ==
    IF cur < NSlots
    THEN cur' = cur + 1 /\ act' = a /\ epc' = "visit"
    ELSE cur' = 1 /\ act' = FALSE /\ epc' = IF a THEN "top" ELSE "idle"

\* finish(slot, ...) for slot k and its job j: execution.Reset (a failure
\* calls shutdown), free the slot's voice, clear the slot, send the result.
\* The shutdown is in the caller of Finish.
Finish(k, j) ==
    /\ sends' = [sends EXCEPT ![j] = @ + 1]
    /\ slotJob' = [slotJob EXCEPT ![k] = NoJob]

ResetCauses == IF ResetCanFail THEN {"none", "reset"} ELSE {"none"}

\* The top of the loop: the select over stopCh with a default.
LoopTop ==
    /\ epc = "top"
    /\ epc' = IF accepting THEN "visit" ELSE "wg"
    /\ UNCHANGED <<callVars, jobVars, admVars, cur, act, slotJob, unloadVars>>

\* The stop branch: submitWG.Wait returns, finish every slot that has a job,
\* send stopErr to every job still on the queue (claimed or not), return,
\* and the deferred close(doneCh).
LoopExit ==
    /\ epc = "wg"
    /\ submitters = 0
    /\ sends' = [c \in Callers |->
                   IF c \in SlotJobs \cup Range(queue) THEN sends[c] + 1 ELSE sends[c]]
    /\ slotJob' = [k \in Slots |-> NoJob]
    /\ queue' = <<>>
    /\ epc' = "exited"
    /\ UNCHANGED <<callVars, claimer, started, steps, accepting, stopErr,
                   submitters, cur, act, unloadVars>>

\* The per-slot loop, first part: a slot without a job takes one from
\* requestQ if there is one (select with default) and claims it.  A job the
\* caller has claimed is dropped and the slot stays empty.
Visit ==
    /\ epc = "visit"
    /\ IF slotJob[cur] # NoJob
       THEN /\ epc' = "check"
            /\ UNCHANGED <<claimer, queue, cur, act, slotJob>>
       ELSE IF queue = <<>>
       THEN /\ Advance(act)
            /\ UNCHANGED <<claimer, queue, slotJob>>
       ELSE LET j == Head(queue)
            IN  /\ queue' = Tail(queue)
                /\ IF claimer[j] = "none"
                   THEN /\ claimer' = [claimer EXCEPT ![j] = "loop"]
                        /\ slotJob' = [slotJob EXCEPT ![cur] = j]
                        /\ epc' = "check"
                        /\ UNCHANGED <<cur, act>>
                   ELSE /\ Advance(TRUE)
                        /\ UNCHANGED <<claimer, slotJob>>
    /\ UNCHANGED <<callVars, sends, started, steps, accepting, stopErr,
                   submitters, unloadVars>>

\* The per-slot loop, second part: active = true; skip the slot if stopCh
\* is closed; finish the job if its context is done; else start a step.
Check ==
    LET j == slotJob[cur]
    IN  /\ epc = "check"
        /\ IF ~accepting
           THEN /\ Advance(TRUE)
                /\ UNCHANGED <<sends, started, slotJob, accepting, stopErr>>
           ELSE IF cancelled[j]
           THEN /\ \E rc \in ResetCauses : Shutdown(rc)
                /\ Finish(cur, j)
                /\ Advance(TRUE)
                /\ UNCHANGED started
           ELSE /\ started' = [started EXCEPT ![j] = TRUE]
                /\ epc' = "native"
                /\ act' = TRUE
                /\ UNCHANGED <<sends, slotJob, cur, accepting, stopErr>>
        /\ UNCHANGED <<callVars, claimer, steps, submitters, queue, unloadVars>>

StepKinds ==
    {"done"} \cup (IF StepCanFail THEN {"err"} ELSE {})
             \cup (IF FatalCanHappen THEN {"fatal"} ELSE {})

CompleteStep(kind) ==
    /\ epc = "native"
    /\ \E rc \in ResetCauses : Shutdown(IF kind = "fatal" THEN "fatal" ELSE rc)
    /\ Finish(cur, slotJob[cur])
    /\ Advance(TRUE)
    /\ UNCHANGED <<callVars, claimer, started, steps, submitters, queue, unloadVars>>

\* speechEngine.step returns (prepare and execution.Step, native).  The job
\* needs another round, or it is done or failed: finish it.  A fatal error
\* calls shutdown before finish.
StepEnd ==
    \/ /\ epc = "native"
       /\ steps[slotJob[cur]] < MaxSteps
       /\ steps' = [steps EXCEPT ![slotJob[cur]] = @ + 1]
       /\ Advance(TRUE)
       /\ UNCHANGED <<callVars, claimer, started, submitters, queue, unloadVars,
                      sends, slotJob, accepting, stopErr>>
    \/ \E kind \in StepKinds : CompleteStep(kind)

\* Nothing was active: the select over requestQ (the job goes to slot 0
\* if this loop claims it) and stopCh.
Idle ==
    /\ epc = "idle"
    /\ \/ /\ queue # <<>>
          /\ queue' = Tail(queue)
          /\ IF claimer[Head(queue)] = "none"
             THEN /\ claimer' = [claimer EXCEPT ![Head(queue)] = "loop"]
                  /\ slotJob' = [slotJob EXCEPT ![1] = Head(queue)]
             ELSE UNCHANGED <<claimer, slotJob>>
       \/ /\ ~accepting
          /\ UNCHANGED <<queue, claimer, slotJob>>
    /\ epc' = "top"
    /\ UNCHANGED <<callVars, sends, started, steps, accepting, stopErr,
                   submitters, cur, act, unloadVars>>

-----------------------------------------------------------------------------
(* Model.Unload, as far as the speech runtime is concerned. *)

\* unloadMu.TryLock, check unloadComplete, unloaded.Store(true) under readyMu
\* (so a Model.Ready probe never reads m.speech once cleanup may free it;
\* DeadSpeech.tla has the probe). A concurrent call returns busy, a
\* completed one returns nil; neither changes state. Only cleanup is
\* retried, never admission.
UnloadMark ==
    /\ upc \in {"idle", "failed"}
    /\ unloaded' = TRUE
    /\ upc' = "stop"
    /\ UNCHANGED <<callVars, jobVars, admVars, loopVars, freed>>

\* speechEngine.stop: shutdown(errSpeechEngineStopped).
StopShutdown ==
    /\ upc = "stop"
    /\ Shutdown("stopped")
    /\ upc' = "stopWait"
    /\ UNCHANGED <<callVars, jobVars, submitters, queue, loopVars, unloaded, freed>>

\* speechEngine.stop: the select sees doneCh and returns nil.
StopDone ==
    /\ upc = "stopWait"
    /\ epc = "exited"
    /\ upc' = "streams"
    /\ UNCHANGED <<callVars, jobVars, admVars, loopVars, unloaded, freed>>

\* speechEngine.stop: the select sees ctx.Done (even if doneCh is also
\* closed). Unload unlocks but leaves unloaded set.
StopTimeout ==
    /\ UnloadCanTimeOut
    /\ upc = "stopWait"
    /\ upc' = "failed"
    /\ UNCHANGED <<callVars, jobVars, admVars, loopVars, unloaded, freed>>

\* The loop over activeStreams.Load() sees zero.
StreamsDrained ==
    /\ upc = "streams"
    /\ streams = 0
    /\ upc' = "free"
    /\ UNCHANGED <<callVars, jobVars, admVars, loopVars, unloaded, freed>>

\* drain.Wait sees ctx.Done while waiting for active streams.
StreamsTimeout ==
    /\ UnloadCanTimeOut
    /\ upc = "streams"
    /\ streams > 0
    /\ upc' = "failed"
    /\ UNCHANGED <<callVars, jobVars, admVars, loopVars, unloaded, freed>>

\* m.speech.free(); m.speech = nil.
UnloadFree ==
    /\ upc = "free"
    /\ freed' = TRUE
    /\ upc' = "done"
    /\ UNCHANGED <<callVars, jobVars, admVars, loopVars, unloaded>>

-----------------------------------------------------------------------------
CallStep(c) ==
    \/ OpAdd(c) \/ OpChk(c) \/ RunCheck(c) \/ RunAdmit(c) \/ RunEnqueue(c)
    \/ RunSubmitDone(c) \/ RunWait(c) \/ RunWaitResult(c) \/ End(c)

LoopStep ==
    \/ LoopTop \/ LoopExit \/ Visit \/ Check \/ StepEnd \/ Idle

UnloadStep ==
    \/ StopShutdown \/ StopDone \/ StreamsDrained \/ UnloadFree

Next ==
    \/ \E c \in Callers : Start(c) \/ CallStep(c) \/ Cancel(c)
    \/ LoopStep
    \/ UnloadMark \/ UnloadStep \/ StopTimeout \/ StreamsTimeout

\* Code that has started keeps running; a native step returns.  New calls,
\* cancellation, the start of an Unload and the end of its context are up
\* to the environment and may never happen.
Fairness ==
    /\ \A c \in Callers : WF_vars(CallStep(c))
    /\ WF_vars(LoopStep)
    /\ WF_vars(UnloadStep)

Spec == Init /\ [][Next]_vars /\ Fairness

-----------------------------------------------------------------------------
(* Safety.  Each of these must hold in every reachable state. *)

\* Rule 1.  20.5.3: "A permit lasts through the return of a synchronous
\* operation" and "A caller's deadline does not prove that native work has
\* stopped."  A job the loop holds in a slot (prepare, step, Reset) belongs
\* to a caller still inside run, so the permit and the stream count cover
\* every native call made for it.
NoWorkAfterReturn ==
    \A k \in Slots : slotJob[k] # NoJob => pc[slotJob[k]] \in Enqueued

\* Rule 3.  A job its caller has claimed is never started and never sits in
\* a slot; native work only ever starts on a job the loop claimed.
ClaimedNeverStarted ==
    \A c \in Callers :
        /\ started[c] => claimer[c] = "loop"
        /\ claimer[c] = "caller" => c \notin SlotJobs

\* Rule 2, safety part.  A caller that waits for its result has a job
\* somewhere the loop will look, or its result is already in resultCh.
NoLostJob ==
    \A c \in Callers :
        pc[c] \in Enqueued /\ sends[c] = 0 => c \in Range(queue) \cup SlotJobs

\* A caller that lost the claim is owed a result by the loop.
LostClaimIsOwned ==
    \A c \in Callers : pc[c] = "waitRes" => claimer[c] = "loop"

\* When the engine goroutine is gone, nothing is queued or in a slot and
\* every caller waiting in run has its answer in resultCh.
ExitAnswersAll ==
    epc = "exited" =>
        /\ queue = <<>>
        /\ SlotJobs = {}
        /\ \A c \in Callers : pc[c] \in Enqueued => sends[c] > 0

\* resultCh has room for one value: a second send would block the loop.
OneResultPerJob == \A c \in Callers : sends[c] <= 1

\* 20.5.3: "Release each owned permit, counter, reservation and worker
\* exactly once, including early errors."  submitWG counts the callers
\* between the Add and the Done.
SubmittersMatch ==
    submitters = Cardinality({c \in Callers : pc[c] \in {"enq", "wgOk", "wgErr"}})

\* Same sentence, for Model.activeStreams.
StreamsMatch ==
    streams = Cardinality({c \in Callers : pc[c] \in Counted})

\* A run that returns "cancel" had its context end.
OutcomeJustified ==
    \A c \in Callers :
        /\ how[c] = "cancel" => cancelled[c]
        /\ how[c] = "stopped" => ~accepting
        /\ how[c] = "unloading" => upc # "idle"

\* Rule 4.  stop returns nil only after doneCh is closed: the engine
\* goroutine is gone and no native call follows.
StopMeansExited ==
    upc \in {"streams", "free", "done"} => epc = "exited"

\* Rule 4.  speechEngine.free (and m.speech = nil) runs only when the engine
\* goroutine is gone and no caller is inside run, where m.speech is read.
NoUseAfterFree ==
    freed => /\ epc = "exited"
             /\ \A c \in Callers : pc[c] \notin InRun

\* Rule 5.  20.5.3: "Check the backend's shutdown contract before reusing a
\* handle."  A model that is not marked unloaded runs its speech engine,
\* unless a native failure shut the engine down.
LoadedMeansRunning ==
    ~unloaded => accepting \/ stopErr \in {"fatal", "reset"}

\* Losing the stop or drain race leaves a closed but retryable handle.
CanRetryUnload == upc = "failed" => unloaded /\ ~freed /\ ENABLED UnloadMark

-----------------------------------------------------------------------------
(* Liveness.  Checked under Fairness. *)

\* Rule 2.  A caller that waits on resultCh gets a result on every path:
\* normal finish, cancellation, stop and a fatal shutdown.
WaiterAnswered ==
    \A c \in Callers : pc[c] \in {"wait", "waitRes"} ~> pc[c] \in {"ret", "done"}

\* Every call returns.
CallEnds ==
    \A c \in Callers : pc[c] \notin {"idle", "done"} ~> pc[c] = "done"

\* Once shut down, the engine goroutine exits.
LoopExits ==
    ~accepting ~> epc = "exited"

\* speechEngine.stop returns (nil or the context's error).
StopReturns ==
    upc \in {"stop", "stopWait"} ~> upc \in {"streams", "free", "failed", "done"}

\* Model.Unload returns.
UnloadEnds ==
    upc \in {"stop", "stopWait", "streams", "free"} ~> upc \in {"failed", "done"}
=============================================================================
