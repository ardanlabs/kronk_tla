----------------------------- MODULE ABatchSeq -----------------------------
EXTENDS BatchSeq

\* No input has index zero.
\* @type: <<Int, Int>>;
EmptyRow == <<0, 0>>

\* With two requests and two sequences the first input always fits. Then
\* either a second fits or two successive deferrals end the schedule.
ASSUME MaxSeq = 2 /\ Cardinality(Requests) = 2 /\ QueueDepth = 1

Done(p, n, e, d, b) == {[entries |-> e, remaining |-> p, next |-> n]}
Third(p, n, e, d, b) == PlanStep(Done, p, n, e, d, b)
Second(p, n, e, d, b) == PlanStep(Third, p, n, e, d, b)
Plans(p, n, e, d, b) == PlanStep(Second, p, n, e, d, b)

Next == NextWith(Plans)

\* @type: (Set(a)) => Set(Seq(a));
UpToTwo(S) == {<<>>} \cup {<<x>> : x \in S} \cup {<<x, y>> : x, y \in S}

\* Each call submits at most once. A partially scheduled job may still be
\* active, but neither active nor staged jobs can also be in the queue.
Jobs ==
    /\ Len(queue) <= QueueDepth
    /\ Cardinality(Range(active)) = Len(active)
    /\ Range(queue) \cap (Range(active) \cup EntryJobs) = {}
    /\ \A r \in Range(queue) \cup Range(active) \cup EntryJobs :
          pc[r] \in {"enqOk", "wait", "end", "done"}
    /\ \A r \in Range(active) : next[r] < len[r]
    /\ \A r \in EntryJobs : next[r] = len[r] \/ r \in Range(active)
    /\ \A r \in Requests :
          /\ pc[r] \in {"idle", "opAdd", "opChk", "submit", "enqueue"} \/ r \in Range(queue)
             => next[r] = 0
          /\ pc[r] = "enqOk" /\ res[r] = "none" =>
                 r \in Range(queue) \cup Range(active) \cup EntryJobs

Ownership ==
    /\ (runtime = "pool") <=> (epc = "off")
    /\ epc = "off" => queue = <<>>
    /\ epc \in {"off", "recv", "term", "termWait", "exited"} => active = <<>>
    /\ epc \notin {"chk", "eval", "store", "finish"} => entries = <<>>
    /\ epc \in {"termWait", "exited"} => ~accepting
    /\ epc = "exited" => submitters = 0
    /\ \A r \in Requests :
          /\ pc[r] \in {"submit", "enqueue", "enqOk", "wait"} => runtime = "batchseq"
          /\ pc[r] \in {"acquire", "decode", "read", "release"} => runtime = "pool"
          /\ pc[r] \in {"decode", "read"} => 1 <= next[r] /\ next[r] <= len[r]
          /\ pc[r] = "read" => kv[held[r]] = <<r, next[r]>>

Shutdown ==
    /\ ctxFreed <=> upc = "done"
    /\ unloaded <=> upc \notin {"idle", "failed"}
    /\ shutClosed \/ upc \in {"closeAdm", "closeShut"} => stopped
    /\ upc = "free" => \A r \in Requests : pc[r] \in {"idle", "opAdd", "opChk", "done"}
    /\ runtime = "batchseq" /\ upc \in {"streams", "free"} => batchFreed

\* A pool read has all previous rows. In the engine, next counts both
\* stored rows and the current schedule, up to the Store step.
Progress ==
    /\ \A i \in DOMAIN entries : entries[i][2] <= next[entries[i][1]]
    /\ \A r \in Requests :
          /\ res[r] = "stopped" => stopped \/ ~accepting
          /\ \A k \in 1..MaxItems :
                /\ k > len[r] => outs[r][k] = NoRow
                /\ pc[r] \in {"decode", "read"} /\ k < next[r] => outs[r][k] = <<r, k>>
                /\ r \in Range(active) \cup EntryJobs /\ ~cancelled[r] /\ k <= next[r]
                   => outs[r][k] = <<r, k>> \/ (epc # "finish" /\ <<r, k>> \in Range(entries))

IndInv ==
    /\ StateTypes
    /\ queue \in UpToTwo(Requests)
    /\ active \in UpToTwo(Requests)
    /\ entries \in UpToTwo(Inputs)
    /\ Jobs
    /\ Ownership
    /\ Shutdown
    /\ Progress
    /\ SeqWithinCapacity
    /\ OneSequencePerInput
    /\ RowsStayHome
    /\ ResultsInOrder
    /\ OkMeansComplete
    /\ OutcomeJustified
    /\ NoLostJob
    /\ ExitAnswersAll
    /\ SubmittersMatch
    /\ StreamsMatch
    /\ PoolExclusive
    /\ QuiescentClean
    /\ NoUseAfterFree
    /\ UnloadMeansIdle
=============================================================================
