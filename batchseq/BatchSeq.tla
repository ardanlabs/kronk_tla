------------------------------ MODULE BatchSeq ------------------------------
(***************************************************************************)
(* One handle in sdk/kronk/model: Embeddings or Rerank (embed.go,         *)
(* rerank.go, batchseq_engine.go, batchseq_plan.go), or one submission    *)
(* from Decision (decision_protocol.go, decision_scheduler.go,             *)
(* decision_schedule.go, decision_engine.go). All three count the caller  *)
(* with beginActiveOperation. The engine goroutine owns the shared native *)
(* batch and context, even after a cancelled caller leaves. Model.Unload  *)
(* (model.go) waits for both doneCh and drain.Wait before freeing either. *)
(* Kronk.Embeddings and Kronk.Rerank (sdk/kronk) put the handle's counter *)
(* in the context (drain.ActiveStreamsKey).  A caller of run that leaves  *)
(* on ctx.Done adds one to it for its job, and job.complete takes it      *)
(* back, so Kronk.ActiveStreams covers the job until the engine has       *)
(* answered it.  Kronk.Decision and direct callers of this package carry  *)
(* no such key.                                                           *)
(* Manual sections 20.5.3 and 20.5.5 give the rules checked below.        *)
(*                                                                         *)
(* The engines share submission, collection, evaluation and completion.  *)
(* Decision scales the queue by sequence count, rotates skipped jobs,     *)
(* can recover from some decode failures and sets stopped on termination. *)
(* BatchSeq reserves skipped jobs' places in the next round.              *)
(*                                                                         *)
(* Each action is one step that the Go code performs without another       *)
(* goroutine being able to observe a half-way state (one mutex section,    *)
(* one atomic operation, one channel operation).  The comment on each      *)
(* action names the Go code it stands for.  When that code changes,        *)
(* change the action with it.                                              *)
(*                                                                         *)
(* An input is the pair <<request, index>>.  The row that a decode         *)
(* produces for a sequence is the input that was staged on that sequence,  *)
(* so a row that reaches the wrong request or the wrong index is visible.  *)
(*                                                                         *)
(* Some steps take more than one Go statement.  Each is safe for the       *)
(* reason given:                                                           *)
(*   - A loop of the engine goroutine that reads contexts or completes     *)
(*     jobs is one step.  The store loop reads a job's context once per    *)
(*     entry, not once per job; the steps read it once.  The jobs are      *)
(*     independent and a context only ever goes from live to cancelled,    *)
(*     so every read can be moved to the end of its loop.                  *)
(*   - Only the caller sees its context before submission. OpChk includes *)
(*     those checks up to the first ctx.Err in run.                       *)
(*   - Work that only the engine goroutine can see (building the schedule) *)
(*     is part of the step that precedes it.                               *)
(*   - job.complete is one section of job.mu (Decision: a sync.Once)       *)
(*     around a send on a channel with room for one value.  It is          *)
(*     modelled as "the first completion wins" and never blocks, whether   *)
(*     or not the caller still waits.                                      *)
(*   - A caller that leaves on ctx.Done takes job.mu, reads job.completed  *)
(*     and adds to the handle's counter.  The select has already chosen    *)
(*     ctx.Done, and a context stays done, so the choice and the section   *)
(*     are one step at the time of the section.                            *)
(*   - The handle's own count of the caller (acquireAdmission to           *)
(*     releaseAdmission) is not a variable.  It is taken before            *)
(*     beginActiveOperation and given back after endActiveOperation, so    *)
(*     a caller that Model.activeStreams counts is counted by the handle.  *)
(*   - Unload's wait loop may see ctx.Done after activeStreams reached     *)
(*     zero; UnloadTimeout needs activeStreams > 0.  Such a run ends as    *)
(*     one where the timeout comes just before the last End, with every    *)
(*     caller that was refused in between refused before it.               *)
(*                                                                         *)
(* Left out: model load, generation slots, invalid inputs, media and      *)
(* protocol preparation, tokens, output widths, trimming and scoring. A   *)
(* row stands for all outputs of one item. Only valid jobs that fit an    *)
(* empty batch reach the scheduler. A request identity is used once. The *)
(* Kronk-level permit is covered by Admission.tla.                        *)
(*                                                                         *)
(* Run:  the command is at the top of BatchSeq.cfg and BatchSeqLive.cfg    *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
    \* @type: Set(Int);
    Requests,          \* concurrent callers of Embeddings, Rerank or Decision
    \* @type: Int;
    MaxItems,          \* a request has 1..MaxItems inputs
    \* @type: Int;
    MaxSeq,            \* batchSeqEngine.maxSeq: sequences in one decode
    \* @type: Int;
    QueueDepth,        \* configured depth; Decision scales by MaxSeq
    \* @type: Set(Str);
    Runtimes,          \* which runtimes to check: "batchseq", "decision"
    \* @type: Set(Str);
    DecodeFailures,    \* how a decode may fail: "fatal", "retryable", or not at all
    \* @type: Bool;
    TokenLimitSplits,  \* TRUE: an input after the first may not fit the token limit
    \* @type: Int;
    MaxCancels,        \* how many callers' contexts may end in one run
    \* @type: Bool;
    UnloadCanTimeOut,  \* TRUE: the context given to Model.Unload may end while it
                       \* waits.  Always possible in Go: Unload gives a context with
                       \* no deadline one of 5 seconds.
    \* @type: Bool;
    JobHoldsHandle,    \* TRUE: the caller's context carries drain.ActiveStreamsKey
                       \* (Kronk.Embeddings and Kronk.Rerank since Kronk PR 1378).
                       \* FALSE: sdk/kronk/model called directly, and Kronk before
                       \* that change.  Decision never reads the key.
    \* @type: <<Int, Int>>;
    NoRow

ASSUME /\ MaxItems \in Nat \ {0}
       /\ MaxSeq \in Nat \ {0}
       /\ QueueDepth \in Nat \ {0}
       /\ Runtimes \subseteq {"batchseq", "decision"} /\ Runtimes # {}
       \* evaluateSchedule reports every failure as fatal.  "retryable" is the
       \* other branch of processLoop.  For embedding and rerank only a test
       \* evaluator reaches it.  The decision engine reaches it in production
       \* (decision_engine.go: a decode code above 0 followed by a clean clear).
       /\ DecodeFailures \subseteq {"fatal", "retryable"}
       /\ MaxCancels \in Nat
       /\ TokenLimitSplits \in BOOLEAN
       /\ UnloadCanTimeOut \in BOOLEAN
       /\ JobHoldsHandle \in BOOLEAN

VARIABLES
    \* @type: Str;
    runtime,     \* which runtime Model init chose (m.batchSeq or m.decision)
    \* @type: Int -> Int;
    len,         \* len[r]: number of inputs of request r
    \* @type: Int -> Str;
    pc,          \* pc[r]: where request r is
    \* @type: Int -> Bool;
    cancelled,   \* cancelled[r]: r's context is done
    \* @type: Int -> Str;
    outcome,     \* outcome[r]: what r's call returned
    \* @type: Int -> (Int -> <<Int, Int>>);
    rows,        \* rows[r]: the rows r's call returned
    \* @type: Int;
    streams,     \* Model.activeStreams
    \* @type: Bool;
    unloaded,    \* Model.unloaded
    \* @type: Str;
    upc,         \* where Model.Unload is
    \* @type: Bool;
    batchFreed,  \* the reusable batch has been freed
    \* @type: Bool;
    ctxFreed,    \* the native context has been freed
    \* The sequence-batch engine.
    \* @type: Bool;
    stopped,     \* stop requested by Unload; Decision can also stop itself
    \* @type: Bool;
    accepting,   \* batchSeqEngine.accepting; admissionCh is closed when FALSE
    \* @type: Bool;
    shutClosed,  \* shutdownCh is closed
    \* @type: Str;
    engErr,      \* batchSeqEngine.err
    \* @type: Int;
    submitters,  \* batchSeqEngine.submitWG
    \* @type: Seq(Int);
    queue,       \* batchSeqEngine.requestQ
    \* @type: Str;
    epc,         \* where processLoop is; "exited" also means doneCh is closed
    \* @type: Seq(Int);
    active,      \* processLoop's active jobs, in scheduling order
    \* @type: Seq(<<Int, Int>>);
    entries,     \* schedule.entries: entry i is staged on sequence i
    \* @type: Str;
    termErr,     \* the error processLoop passes to terminate
    \* @type: Int -> Int;
    next,        \* next[r]: job.next
    \* @type: Int -> (Int -> <<Int, Int>>);
    outs,        \* outs[r]: job.outputs
    \* @type: Int -> Str;
    res,         \* res[r]: what job.complete put into resultCh
    \* @type: Int -> Bool;
    held         \* held[r]: job.active is set: the job holds one count of
                 \* Kronk.activeStreams for a caller that has left

cfgVars    == <<runtime, len>>
unloadVars == <<unloaded, upc, batchFreed, ctxFreed>>
admVars    == <<stopped, accepting, shutClosed, engErr>>
loopVars   == <<epc, active, entries, termErr>>
jobVars    == <<next, outs, res, held>>
callVars   == <<pc, cancelled, outcome, rows>>

vars == <<cfgVars, callVars, streams, unloadVars, admVars, submitters, queue,
          loopVars, jobVars>>

QueueCap == IF runtime = "decision" THEN MaxSeq * QueueDepth ELSE QueueDepth

Inputs == Requests \X (1..MaxItems)

\* @type: (Seq(a)) => Set(a);
Range(s) == {s[i] : i \in DOMAIN s}

\* The requests that have an input in the current schedule
\* (batchSeqScheduleJobs).
EntryJobs == {e[1] : e \in Range(entries)}

\* Results a job can be completed with, and outcomes a call can return.
\*   "decode"      the shared decode this request took part in failed and
\*                 ended the engine
\*   "recovered"   the decode it took part in failed and the engine went on
\*   "collateral"  a decode this request took no part in failed
\*   "unloading"   beginActiveOperation refused the call
Results  == {"ok", "cancel", "stopped", "decode", "recovered", "collateral"}
Outcomes == Results \cup {"unloading"}

\* The error of a fatal evaluation, as a participant or a bystander gets it.
FatalResults == {"decode", "collateral"}

\* batchSeqEngine.stoppedErr: the stored error, else errBatchSeqStopped.
StopCause == IF engErr = "decode" THEN "decode" ELSE "stopped"

\* What a request that took no part in the failing step is told.
Told(cause) == IF cause = "decode" THEN "collateral" ELSE "stopped"

NoResults == [r \in Requests |-> "none"]

\* The engine reads the key only in batchSeqEngine.run.
Keyed == JobHoldsHandle /\ runtime = "batchseq"

\* job.complete for every request r with want[r] # "none".  Only the first
\* completion of a job has any effect; it also gives back the count the job
\* holds (j.active.Add(-1)), in the same section of job.mu.
\* @type: (Int -> Str) => Bool;
Complete(want) ==
    /\ res' = [r \in Requests |-> IF res[r] = "none" THEN want[r] ELSE res[r]]
    /\ held' = [r \in Requests |-> held[r] /\ ~(res[r] = "none" /\ want[r] # "none")]

All(S, result) == [r \in Requests |-> IF r \in S THEN result ELSE "none"]

NotCancelled(r) == ~cancelled[r]

\* scheduleBatchSeq: every schedule it can build from the jobs in pending.
\* It visits the jobs in turn and takes the next input of each.  A job with
\* inputs left goes to the back of the line; a job with none leaves it.  The
\* loop ends when the schedule holds MaxSeq inputs or no job is left.
\*
\* BatchSeq keeps skipped jobs in a separate list for the next batch.
\* Decision rotates them to the tail until a full pass takes nothing.
\* Keep that tail in deferred until the next take, then splice it back
\* before the job that just got a turn. A blocked item cannot fit later
\* in the same batch. TokenLimitSplits also abstracts output capacity and
\* the exclusive decision joint-score batch (no further input fits).
\* TLC recurses through Plans; Apalache unrolls the same step (ABatchSeq).
\* @typeAlias: plans = Set({entries: Seq(<<Int, Int>>), remaining: Seq(Int), next: Int -> Int});
\* @typeAlias: planner = (Seq(Int), Int -> Int, Seq(<<Int, Int>>), Seq(Int), Set(Int)) => $plans;
\* @type: ($planner, Seq(Int), Int -> Int, Seq(<<Int, Int>>), Seq(Int), Set(Int)) => $plans;
PlanStep(Plans(_, _, _, _, _), pending, nx, ents, deferred, blocked) ==
    IF pending = <<>> \/ Len(ents) = MaxSeq
    THEN {[entries |-> ents, remaining |-> deferred \o pending, next |-> nx]}
    ELSE LET j    == Head(pending)
             rest == Tail(pending)
             todo == IF runtime = "decision" THEN rest \o deferred ELSE rest
             nx2  == [nx EXCEPT ![j] = @ + 1]
             take == Plans(IF nx2[j] = len[j] THEN todo ELSE Append(todo, j),
                           nx2, Append(ents, <<j, nx2[j]>>),
                           IF runtime = "decision" THEN <<>> ELSE deferred, blocked)
             skip == Plans(rest, nx, ents, Append(deferred, j), blocked \cup {j})
         IN  IF j \in blocked THEN skip
             ELSE take \cup (IF TokenLimitSplits /\ ents # <<>> THEN skip ELSE {})

\* The sequence domains are separate so induction can use finite bounds.
StateTypes ==
    /\ runtime \in Runtimes
    /\ len \in [Requests -> 1..MaxItems]
    /\ pc \in [Requests -> {"idle", "opAdd", "opChk", "submit", "enqueue",
                            "enqOk", "enqErr", "wait", "end", "done"}]
    /\ cancelled \in [Requests -> BOOLEAN]
    /\ outcome \in [Requests -> Outcomes \cup {"none"}]
    /\ rows \in [Requests -> [1..MaxItems -> Inputs \cup {NoRow}]]
    /\ streams \in Nat
    /\ unloaded \in BOOLEAN
    /\ upc \in {"idle", "stop", "closeAdm", "closeShut", "stopWait", "streams",
                "freeBatch", "free", "failed", "done"}
    /\ batchFreed \in BOOLEAN
    /\ ctxFreed \in BOOLEAN
    /\ stopped \in BOOLEAN
    /\ accepting \in BOOLEAN
    /\ shutClosed \in BOOLEAN
    /\ engErr \in {"none", "stopped", "decode"}
    /\ submitters \in Nat
    /\ epc \in {"top", "recv", "recvChk", "collect", "schedule", "chk",
                "eval", "store", "finish", "termFlag", "term", "termJobs",
                "termWait", "exited"}
    /\ termErr \in {"stopped", "decode"}
    /\ next \in [Requests -> 0..MaxItems]
    /\ outs \in [Requests -> [1..MaxItems -> Inputs \cup {NoRow}]]
    /\ res \in [Requests -> Results \cup {"none"}]
    /\ held \in [Requests -> BOOLEAN]

TypeOK ==
    /\ StateTypes
    /\ queue \in Seq(Requests) /\ Len(queue) <= QueueCap
    /\ active \in Seq(Requests)
    /\ entries \in Seq(Inputs)

Init ==
    /\ runtime \in Runtimes
    /\ len \in [Requests -> 1..MaxItems]
    /\ pc = [r \in Requests |-> "idle"]
    /\ cancelled = [r \in Requests |-> FALSE]
    /\ outcome = [r \in Requests |-> "none"]
    /\ rows = [r \in Requests |-> [k \in 1..MaxItems |-> NoRow]]
    /\ streams = 0
    /\ unloaded = FALSE
    /\ upc = "idle"
    /\ batchFreed = FALSE
    /\ ctxFreed = FALSE
    /\ stopped = FALSE
    /\ accepting = TRUE
    /\ shutClosed = FALSE
    /\ engErr = "none"
    /\ submitters = 0
    /\ queue = <<>>
    /\ epc = "top"
    /\ active = <<>>
    /\ entries = <<>>
    /\ termErr = "stopped"
    /\ next = [r \in Requests |-> 0]
    /\ outs = [r \in Requests |-> [k \in 1..MaxItems |-> NoRow]]
    /\ res = NoResults
    /\ held = [r \in Requests |-> FALSE]

-----------------------------------------------------------------------------
(* The caller: Model.Embeddings, Model.Rerank or Model.Decision. *)

\* The call returns result before it reached the wait for its job.
Return(r, result, at) ==
    /\ outcome' = [outcome EXCEPT ![r] = result]
    /\ pc' = [pc EXCEPT ![r] = at]

\* beginActiveOperation, first look at Model.unloaded.
Start(r) ==
    /\ pc[r] = "idle"
    /\ IF unloaded THEN Return(r, "unloading", "done")
       ELSE pc' = [pc EXCEPT ![r] = "opAdd"] /\ UNCHANGED outcome
    /\ UNCHANGED <<cfgVars, cancelled, rows, streams, unloadVars, admVars,
                   submitters, queue, loopVars, jobVars>>

\* beginActiveOperation: activeStreams.Add(1).
OpAdd(r) ==
    /\ pc[r] = "opAdd"
    /\ streams' = streams + 1
    /\ pc' = [pc EXCEPT ![r] = "opChk"]
    /\ UNCHANGED <<cfgVars, cancelled, outcome, rows, unloadVars, admVars,
                   submitters, queue, loopVars, jobVars>>

\* beginActiveOperation, second look at Model.unloaded; then ctx.Err()
\* during preparation and at the top of run, before a job exists.
OpChk(r) ==
    /\ pc[r] = "opChk"
    /\ IF unloaded
       THEN /\ streams' = streams - 1
            /\ Return(r, "unloading", "done")
       ELSE /\ UNCHANGED streams
            /\ IF cancelled[r] THEN Return(r, "cancel", "end")
               ELSE pc' = [pc EXCEPT ![r] = "submit"] /\ UNCHANGED outcome
    /\ UNCHANGED <<cfgVars, cancelled, rows, unloadVars, admVars, submitters,
                   queue, loopVars, jobVars>>

\* beginSubmit: one section of submitMu.
Submit(r) ==
    /\ pc[r] = "submit"
    /\ IF accepting
       THEN /\ submitters' = submitters + 1
            /\ pc' = [pc EXCEPT ![r] = "enqueue"]
            /\ UNCHANGED outcome
       ELSE /\ Return(r, Told(StopCause), "end")
            /\ UNCHANGED submitters
    /\ UNCHANGED <<cfgVars, cancelled, rows, streams, unloadVars, admVars,
                   queue, loopVars, jobVars>>

\* enqueue: the select over requestQ, ctx.Done and admissionCh.
Enqueue(r) ==
    /\ pc[r] = "enqueue"
    /\ \/ /\ Len(queue) < QueueCap
          /\ queue' = Append(queue, r)
          /\ pc' = [pc EXCEPT ![r] = "enqOk"]
          /\ UNCHANGED outcome
       \/ /\ cancelled[r]
          /\ Return(r, "cancel", "enqErr")
          /\ UNCHANGED queue
       \/ /\ ~accepting
          /\ Return(r, Told(StopCause), "enqErr")
          /\ UNCHANGED queue
    /\ UNCHANGED <<cfgVars, cancelled, rows, streams, unloadVars, admVars,
                   submitters, loopVars, jobVars>>

\* enqueue: the deferred submitWG.Done.
EnqueueDone(r) ==
    /\ pc[r] \in {"enqOk", "enqErr"}
    /\ submitters' = submitters - 1
    /\ pc' = [pc EXCEPT ![r] = IF pc[r] = "enqOk" THEN "wait" ELSE "end"]
    /\ UNCHANGED <<cfgVars, cancelled, outcome, rows, streams, unloadVars,
                   admVars, queue, loopVars, jobVars>>

\* run: the select over job.resultCh, ctx.Done and doneCh.  A cancelled
\* caller leaves; whatever the engine sends later stays in the channel.
\* With the handle's counter in its context it first takes job.mu and, if
\* the job is not completed, adds one to the counter and stores it in
\* job.active.
Wait(r) ==
    /\ pc[r] = "wait"
    /\ \/ /\ res[r] # "none"
          /\ outcome' = [outcome EXCEPT ![r] = res[r]]
          /\ rows' = [rows EXCEPT ![r] = IF res[r] = "ok" THEN outs[r] ELSE @]
          /\ UNCHANGED held
       \/ /\ cancelled[r]
          /\ outcome' = [outcome EXCEPT ![r] = "cancel"]
          /\ held' = [held EXCEPT ![r] = Keyed /\ res[r] = "none"]
          /\ UNCHANGED rows
       \/ /\ epc = "exited"
          /\ res[r] = "none"                 \* the default branch after doneCh
          /\ outcome' = [outcome EXCEPT ![r] = Told(StopCause)]
          /\ UNCHANGED <<rows, held>>
    /\ pc' = [pc EXCEPT ![r] = "end"]
    /\ UNCHANGED <<cfgVars, cancelled, streams, unloadVars, admVars,
                   submitters, queue, loopVars, next, outs, res>>

\* The deferred endActiveOperation.
End(r) ==
    /\ pc[r] = "end"
    /\ streams' = streams - 1
    /\ pc' = [pc EXCEPT ![r] = "done"]
    /\ UNCHANGED <<cfgVars, cancelled, outcome, rows, unloadVars, admVars,
                   submitters, queue, loopVars, jobVars>>

\* The caller's context ends: cancellation or a deadline, at any moment of
\* the call.  (A context that is done before the call behaves like one that
\* ends before the first look at it.)
Cancel(r) ==
    /\ pc[r] \notin {"idle", "done"}
    /\ ~cancelled[r]
    /\ Cardinality({x \in Requests : cancelled[x]}) < MaxCancels
    /\ cancelled' = [cancelled EXCEPT ![r] = TRUE]
    /\ UNCHANGED <<cfgVars, pc, outcome, rows, streams, unloadVars, admVars,
                   submitters, queue, loopVars, jobVars>>

-----------------------------------------------------------------------------
(* The engine goroutine: batchSeqEngine or decisionScheduler.processLoop. *)

\* The top of the loop: stopped.Load().  When stopped: complete the active
\* jobs, drain the queue, go to terminate.
LoopTop ==
    /\ epc = "top"
    /\ IF stopped
       THEN /\ Complete(All(Range(active) \cup Range(queue), Told(StopCause)))
            /\ active' = <<>>
            /\ queue' = <<>>
            /\ termErr' = StopCause
            /\ epc' = "term"
       ELSE /\ epc' = IF active = <<>> THEN "recv" ELSE "collect"
            /\ UNCHANGED <<active, queue, termErr, res, held>>
    /\ UNCHANGED <<cfgVars, callVars, streams, unloadVars, admVars, submitters,
                   entries, next, outs>>

\* The select over shutdownCh and requestQ, taken with nothing active.
Receive ==
    /\ epc = "recv"
    /\ \/ /\ shutClosed
          /\ Complete(All(Range(queue), Told(StopCause)))      \* drain
          /\ queue' = <<>>
          /\ termErr' = StopCause
          /\ epc' = "term"
          /\ UNCHANGED active
       \/ /\ queue # <<>>
          /\ active' = <<Head(queue)>>
          /\ queue' = Tail(queue)
          /\ epc' = "recvChk"
          /\ UNCHANGED <<termErr, res, held>>
    /\ UNCHANGED <<cfgVars, callVars, streams, unloadVars, admVars, submitters,
                   entries, next, outs>>

\* stopped.Load() after a job was received.
ReceiveCheck ==
    /\ epc = "recvChk"
    /\ IF stopped
       THEN /\ Complete(All(Range(active), Told(StopCause)))
            /\ active' = <<>>
            /\ termErr' = StopCause
            /\ epc' = "term"
       ELSE /\ epc' = "collect"
            /\ UNCHANGED <<active, termErr, res, held>>
    /\ UNCHANGED <<cfgVars, callVars, streams, unloadVars, admVars, submitters,
                   queue, entries, next, outs>>

\* collectBatchSeqJobs: take what the queue holds now.  The engine is the
\* only receiver, so the snapshot and the receives are one step.
Collect ==
    /\ epc = "collect"
    /\ active' = active \o queue
    /\ queue' = <<>>
    /\ epc' = "schedule"
    /\ UNCHANGED <<cfgVars, callVars, streams, unloadVars, admVars, submitters,
                   entries, termErr, jobVars>>

\* completeCanceledBatchSeqJobs, then scheduleBatchSeq.  The schedule holds
\* at most MaxSeq inputs; the token limit may end it sooner.
\* @type: ($planner) => Bool;
Schedule(Plans(_, _, _, _, _)) ==
    LET alive == SelectSeq(active, NotCancelled)
        gone  == Range(active) \ Range(alive)
    IN  /\ epc = "schedule"
        /\ Complete(All(gone, "cancel"))
        /\ IF alive = <<>>
           THEN /\ active' = <<>>
                /\ epc' = "top"
                /\ UNCHANGED <<entries, next>>
           ELSE \E s \in Plans(alive, next, <<>>, <<>>, {}) :
                  /\ entries' = s.entries
                  /\ active' = s.remaining
                  /\ next' = s.next
                  /\ epc' = "chk"
        /\ UNCHANGED <<cfgVars, callVars, streams, unloadVars, admVars,
                       submitters, queue, termErr, outs>>

\* stopped.Load() before the decode.
PreDecodeCheck ==
    /\ epc = "chk"
    /\ IF stopped
       THEN /\ Complete(All(EntryJobs \cup Range(active) \cup Range(queue),
                            Told(StopCause)))
            /\ entries' = <<>>
            /\ active' = <<>>
            /\ queue' = <<>>
            /\ termErr' = StopCause
            /\ epc' = "term"
       ELSE /\ epc' = "eval"
            /\ UNCHANGED <<entries, active, queue, termErr, res, held>>
    /\ UNCHANGED <<cfgVars, callVars, streams, unloadVars, admVars, submitters,
                   next, outs>>

\* e.evaluate(schedule): the shared decode returns.  On success the row of
\* sequence i is the input staged on sequence i, which is entries[i].
\* A retryable failure completes the jobs in the schedule and the loop goes
\* on.  A fatal one ends the loop and completes nobody here: the jobs in the
\* schedule and the rest of the active jobs go to terminate, which answers
\* them after it has closed admission.
Evaluate ==
    /\ epc = "eval"
    /\ \/ /\ epc' = "store"
          /\ UNCHANGED <<active, entries, termErr, res, held>>
       \/ /\ "retryable" \in DecodeFailures
          /\ Complete(All(EntryJobs, "recovered"))
          /\ active' = SelectSeq(active, LAMBDA j : j \notin EntryJobs)
          /\ entries' = <<>>
          /\ epc' = "top"
          /\ UNCHANGED termErr
       \/ /\ "fatal" \in DecodeFailures
          /\ termErr' = "decode"
          /\ epc' = IF runtime = "decision" THEN "termFlag" ELSE "term"
          /\ UNCHANGED <<active, entries, res, held>>
    /\ UNCHANGED <<cfgVars, callVars, streams, unloadVars, admVars, submitters,
                   queue, next, outs>>

\* The loop that copies outputs[i] to entry.job.outputs[entry.itemOffset]
\* unless that job's context is done.  Go looks at the context once per
\* entry; a job whose context ends part-way through loses the rest of its
\* rows here, and Finish answers it "cancel" either way.
Store ==
    /\ epc = "store"
    /\ outs' = [r \in Requests |-> [k \in 1..MaxItems |->
                  IF ~cancelled[r] /\ \E i \in DOMAIN entries : entries[i] = <<r, k>>
                  THEN entries[CHOOSE i \in DOMAIN entries : entries[i] = <<r, k>>]
                  ELSE outs[r][k]]]
    /\ epc' = "finish"
    /\ UNCHANGED <<cfgVars, callVars, streams, unloadVars, admVars, submitters,
                   queue, active, entries, termErr, next, res, held>>

\* The loop over schedule.done, then completeCanceledBatchSeqJobs.
Finish ==
    LET finished == {j \in EntryJobs : next[j] = len[j]}
    IN  /\ epc = "finish"
        /\ Complete([r \in Requests |->
                       IF r \in finished THEN (IF cancelled[r] THEN "cancel" ELSE "ok")
                       ELSE IF r \in Range(active) /\ cancelled[r] THEN "cancel"
                       ELSE "none"])
        /\ active' = SelectSeq(active, NotCancelled)
        /\ entries' = <<>>
        /\ epc' = "top"
        /\ UNCHANGED <<cfgVars, callVars, streams, unloadVars, admVars,
                       submitters, queue, termErr, next, outs>>

\* closeAdmission: one section of submitMu.  Only the first call has an
\* effect; the engine and stop may both call it.
CloseAdmission(cause) ==
    IF accepting
    THEN accepting' = FALSE /\ engErr' = cause
    ELSE UNCHANGED <<accepting, engErr>>

\* decisionScheduler.terminate stores stopped before closeAdmission. Only
\* the CAS in stop can observe this store; all nonfatal paths already saw
\* stopped set by Unload. Keep the two actions separate for that race.
DecisionStop ==
    /\ epc = "termFlag"
    /\ epc' = "term"
    /\ UNCHANGED <<cfgVars, callVars, streams, unloadVars, admVars, submitters,
                   queue, active, entries, termErr, jobVars>>

DecisionStopped ==
    runtime = "decision" /\ epc \in {"term", "termJobs", "termWait", "exited"}

\* terminate: closeAdmission, before any job it was given is answered.  Only
\* a fatal evaluation gives it jobs; every other path has answered its own
\* and arrives with none, and completing none is not a step.
Terminate ==
    /\ epc = "term"
    /\ CloseAdmission(termErr)
    /\ epc' = IF active = <<>> /\ entries = <<>> THEN "termWait" ELSE "termJobs"
    /\ UNCHANGED <<cfgVars, callVars, streams, unloadVars, stopped, shutClosed,
                   submitters, queue, active, entries, termErr, jobVars>>

\* terminate: the loop over groups.  The jobs of the failed schedule and the
\* rest of the active jobs all get the evaluation error.
TerminateComplete ==
    /\ epc = "termJobs"
    /\ Complete([r \in Requests |->
                   IF r \in EntryJobs THEN "decode"
                   ELSE IF r \in Range(active) THEN "collateral"
                   ELSE "none"])
    /\ active' = <<>>
    /\ entries' = <<>>
    /\ epc' = "termWait"
    /\ UNCHANGED <<cfgVars, callVars, streams, unloadVars, admVars, submitters,
                   queue, termErr, next, outs>>

\* terminate: submitWG.Wait returns, the last drain, then the deferred
\* close(doneCh). With admission closed and no submitter left
\* nothing can reach the queue between these, so they are one step.
Exit ==
    /\ epc = "termWait"
    /\ submitters = 0
    /\ Complete(All(Range(queue), Told(termErr)))
    /\ queue' = <<>>
    /\ epc' = "exited"
    /\ UNCHANGED <<cfgVars, callVars, streams, unloadVars, admVars, submitters,
                   active, entries, termErr, next, outs>>

-----------------------------------------------------------------------------
(* Model.Unload, as far as these runtimes are concerned. *)

\* Model.Ready: one section of readyMu reads Model.unloaded and then whether
\* the engine's admissionCh is closed.  Unload stores unloaded under the
\* same mutex, so the answer is the one a single look at the moment of its
\* last read gives.
ModelReady == ~unloaded /\ accepting

\* unloadMu.TryLock, check unloadComplete, unloaded.Store(true) under
\* readyMu. Concurrent calls return busy and calls after completion return
\* nil without changes.
UnloadMark ==
    /\ upc \in {"idle", "failed"}
    /\ unloaded' = TRUE
    /\ upc' = "stop"
    /\ UNCHANGED <<cfgVars, callVars, streams, batchFreed, ctxFreed, admVars,
                   submitters, queue, loopVars, jobVars>>

\* stop: stopped.CompareAndSwap(false, true). A prior stop or a decision
\* worker in terminate already set the flag; only the winner closes channels.
StopFlag ==
    /\ upc = "stop"
    /\ stopped' = TRUE
    /\ upc' = IF stopped \/ DecisionStopped THEN "stopWait" ELSE "closeAdm"
    /\ UNCHANGED <<cfgVars, callVars, streams, unloaded, batchFreed, ctxFreed,
                   accepting, shutClosed, engErr, submitters, queue, loopVars, jobVars>>

\* batchSeqEngine.stop: closeAdmission(errBatchSeqStopped).
StopCloseAdmission ==
    /\ upc = "closeAdm"
    /\ CloseAdmission("stopped")
    /\ upc' = "closeShut"
    /\ UNCHANGED <<cfgVars, callVars, streams, unloaded, batchFreed, ctxFreed,
                   stopped, shutClosed, submitters, queue, loopVars, jobVars>>

\* batchSeqEngine.stop: close(shutdownCh).
StopCloseShutdown ==
    /\ upc = "closeShut"
    /\ shutClosed' = TRUE
    /\ upc' = "stopWait"
    /\ UNCHANGED <<cfgVars, callVars, streams, unloaded, batchFreed, ctxFreed,
                   stopped, accepting, engErr, submitters, queue, loopVars, jobVars>>

\* batchSeqEngine.stop(ctx) or the select on decisionScheduler.stop().
StopWait ==
    /\ upc = "stopWait"
    /\ epc = "exited"
    /\ upc' = "streams"
    /\ UNCHANGED <<cfgVars, callVars, streams, unloaded, batchFreed, ctxFreed,
                   admVars, submitters, queue, loopVars, jobVars>>

\* drain.Wait sees activeStreams.Load() == 0.
StreamsDrained ==
    /\ upc = "streams"
    /\ streams = 0
    /\ upc' = "freeBatch"
    /\ UNCHANGED <<cfgVars, callVars, streams, unloaded, batchFreed, ctxFreed,
                   admVars, submitters, queue, loopVars, jobVars>>

\* ctx.Done wins at either wait, even if doneCh is ready too. No resources
\* are freed. Unlock for another attempt without reopening admission.
UnloadTimeout ==
    /\ UnloadCanTimeOut
    /\ upc = "stopWait" \/ (upc = "streams" /\ streams > 0)
    /\ upc' = "failed"
    /\ UNCHANGED <<cfgVars, callVars, streams, unloaded, batchFreed, ctxFreed,
                   admVars, submitters, queue, loopVars, jobVars>>

\* The reusable batch references the context and must go first.
FreeBatch ==
    /\ upc = "freeBatch"
    /\ batchFreed' = TRUE
    /\ upc' = "free"
    /\ UNCHANGED <<cfgVars, callVars, streams, unloaded, ctxFreed, admVars,
                   submitters, queue, loopVars, jobVars>>

\* Synchronize and free the context, clear the engine, set unloadComplete.
UnloadFree ==
    /\ upc = "free"
    /\ ctxFreed' = TRUE
    /\ upc' = "done"
    /\ UNCHANGED <<cfgVars, callVars, streams, unloaded, batchFreed, admVars,
                   submitters, queue, loopVars, jobVars>>

-----------------------------------------------------------------------------
CallStep(r) ==
    \/ OpAdd(r) \/ OpChk(r) \/ Submit(r) \/ Enqueue(r)
    \/ EnqueueDone(r) \/ Wait(r) \/ End(r)

EngineStep(Plans(_, _, _, _, _)) ==
    \/ LoopTop \/ Receive \/ ReceiveCheck \/ Collect \/ Schedule(Plans)
    \/ PreDecodeCheck \/ Evaluate \/ Store \/ Finish \/ DecisionStop \/ Terminate
    \/ TerminateComplete \/ Exit

UnloadStep ==
    \/ StopFlag \/ StopCloseAdmission \/ StopCloseShutdown \/ StopWait
    \/ StreamsDrained \/ FreeBatch \/ UnloadFree

NextWith(Plans(_, _, _, _, _)) ==
    \/ \E r \in Requests : Start(r) \/ CallStep(r) \/ Cancel(r)
    \/ EngineStep(Plans)
    \/ UnloadMark \/ UnloadStep \/ UnloadTimeout

-----------------------------------------------------------------------------
(* Safety.  Each of these must hold in every reachable state. *)

Expected(r) == [k \in 1..MaxItems |-> IF k <= len[r] THEN <<r, k>> ELSE NoRow]

Counted == {"opChk", "submit", "enqueue", "enqOk", "enqErr", "wait", "end"}

\* 20.5.5: "Embedding and reranking process complete inputs or
\* query-document pairs on separate sequences."  Entry i is staged on
\* sequence i, so a decode never needs a sequence the context does not have.
\* This holds by construction of Plans (Go: the loop condition
\* len(schedule.entries) < maxSequences); it guards the model of
\* scheduleBatchSeq, not an interleaving.
SeqWithinCapacity == Len(entries) <= MaxSeq

\* Same sentence: no input sits on two sequences of one decode, so no two
\* sequences produce a row for the same place.
OneSequencePerInput ==
    \A i, j \in DOMAIN entries : i # j => entries[i] # entries[j]

\* 20.5.4: "Preserve the mapping ... from every output row to its job."
\* A row is only ever stored at the request and index it was computed for,
\* cancelled participants included: their rows reach nobody else.
\* For the engine this holds by construction: like evaluateSchedule and
\* the store loop, the model stages entry i on sequence i and stores row i
\* at entries[i], and no other goroutine touches the schedule.
RowsStayHome ==
    \A r \in Requests : \A k \in 1..MaxItems : outs[r][k] \in {NoRow, <<r, k>>}

\* 20.5.5: "Keep result order ... independent of batching."  A call that
\* succeeds returns exactly its own rows, one per input, in input order,
\* however its inputs were split over decodes or mixed with other requests.
ResultsInOrder ==
    \A r \in Requests : outcome[r] = "ok" => rows[r] = Expected(r)

\* The engine never reports success for a job with a row missing.
OkMeansComplete ==
    \A r \in Requests : res[r] = "ok" => outs[r] = Expected(r)

\* 20.5.5: "including cancellation of one participant."  A request fails
\* only for a reason of its own: its context ended, the engine was told to
\* stop, or the model is unloading.  Another participant's cancellation is
\* not on the list.  ("decode" and "collateral" are DecodeFailureIsolated;
\* "recovered" is a failure of the decode the request was in.)
OutcomeJustified ==
    \A r \in Requests :
        /\ outcome[r] = "cancel" => cancelled[r]
        /\ res[r] = "cancel" => cancelled[r]
        /\ outcome[r] = "stopped" => stopped \/ ~accepting
        /\ outcome[r] = "unloading" => upc # "idle"

\* A failed shared decode fails exactly the participants in that decode.
\* evaluateSchedule reports every failure as fatal, and a fatal failure
\* ends the engine: the rest of the backlog, the queue and every later
\* request get the same error.  BatchSeqKnown.cfg lists it.
DecodeFailureIsolated ==
    \A r \in Requests : outcome[r] # "collateral" /\ res[r] # "collateral"

\* A job that a caller waits for is somewhere the engine will look: no job
\* is dropped without an answer.
NoLostJob ==
    \A r \in Requests :
        pc[r] = "wait" /\ res[r] = "none" =>
            r \in Range(queue) \cup Range(active) \cup EntryJobs

\* When the engine goroutine is gone, nothing is queued or active and every
\* enqueued job has its answer.  The default branch after doneCh in run is
\* never needed.
ExitAnswersAll ==
    epc = "exited" =>
        /\ queue = <<>> /\ active = <<>> /\ entries = <<>>
        /\ \A r \in Requests : pc[r] \in {"enqOk", "wait"} => res[r] # "none"

\* 20.5.3: "Release each owned permit, counter, reservation and worker
\* exactly once, including early errors."  The admission count of the
\* engine is the number of callers between beginSubmit and the end of
\* enqueue.  This and StreamsMatch hold by construction of the caller's
\* actions: they fail only if an edit of the model drops or doubles a
\* release.  In Go the guarantee is structural (the defer at the top of
\* enqueue, the defer of endActiveOperation after beginActiveOperation).
SubmittersMatch ==
    submitters = Cardinality({r \in Requests : pc[r] \in {"enqueue", "enqOk", "enqErr"}})

\* Same sentence, for Model.activeStreams.
StreamsMatch ==
    streams = Cardinality({r \in Requests : pc[r] \in Counted})

\* A fatal evaluation error stops the worker even when the caller has left.
FatalStopsWork ==
    termErr = "decode" =>
        epc \in {"termFlag", "term", "termJobs", "termWait", "exited"}

\* terminate: "Close admission before any caller can observe the failure
\* and reacquire."  No job is answered with a fatal evaluation error, and no
\* call returns one, while admissionCh is open.  Model.Ready is false from
\* the first such answer on, so a caller that comes back finds it false.
FatalMeansClosed ==
    \A r \in Requests :
        res[r] \in FatalResults \/ outcome[r] \in FatalResults => ~accepting

\* With no call in progress and the engine gone or waiting on an empty
\* queue, nothing is held.  (A caller that was cancelled can leave its job
\* in the queue; the engine is not at rest until it has taken it.)
QuiescentClean ==
    (/\ \A r \in Requests : pc[r] \in {"idle", "done"}
     /\ epc = "exited" \/ (epc = "recv" /\ queue = <<>>))
    => /\ streams = 0
       /\ submitters = 0
       /\ queue = <<>> /\ active = <<>> /\ entries = <<>>
       /\ \A r \in Requests : ~held[r]

\* Same sentence, for the count a job takes on the handle when its caller
\* leaves.  Only a job the engine has yet to answer holds one, its caller
\* has left on its own context, and the job is somewhere the engine will
\* look: every count is one job.complete away from being given back.
JobCountReturned ==
    \A r \in Requests :
        held[r] => /\ res[r] = "none"
                   /\ cancelled[r]
                   /\ pc[r] \in {"end", "done"}
                   /\ r \in Range(queue) \cup Range(active) \cup EntryJobs

\* Neither a cancelled caller nor a timeout stands in for worker exit.
StopMeansExited ==
    upc \in {"streams", "freeBatch", "free", "done"} => epc = "exited"

\* 20.5.3: "Track active use across the operation so eviction cannot
\* destroy a context that is still in use."  The reusable batch and the
\* native context are freed only after worker exit and the stream drain.
\* A late opAdd can increment the count but opChk will refuse it.
NoUseAfterFree ==
    /\ batchFreed => epc = "exited" /\ \A r \in Requests :
                        pc[r] \in {"idle", "opAdd", "opChk", "done"}
    /\ ctxFreed => epc = "exited" /\ batchFreed

\* A finished Unload leaves no call past beginActiveOperation.
UnloadMeansIdle ==
    upc = "done" => \A r \in Requests : pc[r] \in {"idle", "opAdd", "opChk", "done"}

\* A request the handle counts: its call is in progress, or its job holds
\* the count its caller left behind.
HandleCounts(r) == pc[r] \in Counted \/ held[r]

\* 20.5.3: "A permit lasts through the return of a synchronous operation"
\* and "A caller's deadline does not prove that native work has stopped."
\* 20.5.5: "Release admission when the caller returns, but keep the request
\* in ActiveStreams() until the owner finishes with it."
\* Every input in a running decode belongs to a request that is still
\* counted.  Embeddings and Rerank through a Kronk handle keep this since
\* Kronk PR 1378 (issue 1375): BatchSeqActive.cfg.  Without the counter in
\* the context a cancelled caller returns at once and the decode that
\* carries its inputs runs on for a request nobody counts: Decision
\* (DecisionActive.cfg) and the code before that change
\* (BatchSeqKnown.cfg).
ActiveCoversNativeWork ==
    epc = "eval" => \A r \in EntryJobs : HandleCounts(r)

\* 20.5.3: "Check the backend's shutdown contract before reusing a handle."
\* A model that is not marked unloaded has a running engine, unless a decode
\* failed. A timeout must not make a stopped engine look loaded.
LoadedMeansRunning ==
    ~unloaded /\ engErr # "decode" => ~stopped /\ accepting

CanRetryUnload ==
    upc = "failed" => unloaded /\ ~batchFreed /\ ~ctxFreed /\ ENABLED UnloadMark

-----------------------------------------------------------------------------
(* Liveness.  Checked under Fairness. *)

\* Every call gets an answer, cancelled participants and the calls that
\* share a decode with them included.
RequestEnds ==
    \A r \in Requests : pc[r] \notin {"idle", "done"} ~> pc[r] = "done"

\* A job gives back the count it holds: the handle does not stay busy for
\* a caller that has left.
JobCountEnds == \A r \in Requests : held[r] ~> ~held[r]

\* A worker that shuts down drains all submissions, even after a timeout.
LoopExits == ~accepting ~> epc = "exited"

\* batchSeqEngine.stop returns.
StopReturns ==
    upc \in {"stop", "closeAdm", "closeShut", "stopWait"}
        ~> upc \in {"streams", "freeBatch", "free", "failed", "done"}

\* Model.Unload returns.
UnloadEnds ==
    upc \in {"stop", "closeAdm", "closeShut", "stopWait", "streams", "freeBatch", "free"}
        ~> upc \in {"failed", "done"}
=============================================================================
