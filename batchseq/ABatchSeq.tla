----------------------------- MODULE ABatchSeq -----------------------------
EXTENDS BatchSeq

\* No input has index zero.
\* @type: <<Int, Int>>;
EmptyRow == <<0, 0>>

\* With two requests and two sequences the first input always fits. Then
\* either a second fits or two successive deferrals end the schedule.
ASSUME MaxSeq = 2 /\ Cardinality(Requests) = 2 /\ QueueDepth = 1

Done(p, n, e, d, b) == {[entries |-> e, remaining |-> d \o p, next |-> n]}
Third(p, n, e, d, b) == PlanStep(Done, p, n, e, d, b)
Second(p, n, e, d, b) == PlanStep(Third, p, n, e, d, b)
Plans(p, n, e, d, b) == PlanStep(Second, p, n, e, d, b)

Next == NextWith(Plans)

\* @type: (Set(a)) => Set(Seq(a));
UpToTwo(S) == {<<>>} \cup {<<x>> : x \in S} \cup {<<x, y>> : x, y \in S}

\* Each call submits at most once. A partially scheduled job may still be
\* active, but neither active nor staged jobs can also be in the queue.
Jobs ==
    /\ Len(queue) <= QueueCap
    /\ Cardinality(Range(queue)) = Len(queue)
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

\* A job the engine can still reach has no answer yet. With the handle's
\* counter in the context, such a job is either waited for or holds the
\* count its caller left behind; without it no job holds one.
Counts ==
    /\ \A r \in Range(queue) \cup Range(active) \cup EntryJobs : res[r] = "none"
    /\ \A r \in Requests :
          /\ held[r] => Keyed
          /\ pc[r] \in {"idle", "opAdd", "opChk", "submit", "enqueue", "enqErr"}
             => res[r] = "none" /\ ~held[r]
    /\ Keyed => \A r \in Range(queue) \cup Range(active) \cup EntryJobs :
                    pc[r] \in {"enqOk", "wait"} \/ held[r]

\* terminate holds the failed schedule and the rest of the active jobs
\* until it has closed admission; no other path brings it a job.
Ownership ==
    /\ epc \in {"recv", "termWait", "exited"} => active = <<>>
    /\ epc \notin {"chk", "eval", "store", "finish", "termFlag", "term", "termJobs"}
       => entries = <<>>
    /\ epc \in {"termFlag", "term"} /\ termErr # "decode"
       => active = <<>> /\ entries = <<>>
    /\ epc = "termJobs" => termErr = "decode"
    /\ epc \in {"termJobs", "termWait", "exited"} => ~accepting
    /\ accepting <=> engErr = "none"
    /\ epc = "exited" => submitters = 0
    /\ epc \in {"termFlag", "term"} => stopped \/ termErr = "decode"

Shutdown ==
    /\ ctxFreed <=> upc = "done"
    /\ batchFreed <=> upc \in {"free", "done"}
    /\ unloaded <=> upc # "idle"
    /\ stopped => unloaded
    /\ shutClosed \/ upc \in {"closeAdm", "closeShut"} => stopped
    /\ upc = "freeBatch" => \A r \in Requests : pc[r] \in {"idle", "opAdd", "opChk", "done"}

\* next counts both stored rows and the current schedule, up to Store.
Progress ==
    /\ \A i \in DOMAIN entries : entries[i][2] <= next[entries[i][1]]
    /\ \A r \in Requests :
          /\ res[r] = "stopped" => stopped \/ ~accepting
          /\ \A k \in 1..MaxItems :
                /\ k > len[r] => outs[r][k] = NoRow
                /\ r \in Range(active) \cup EntryJobs /\ ~cancelled[r] /\ k <= next[r]
                   => outs[r][k] = <<r, k>> \/ (epc # "finish" /\ <<r, k>> \in Range(entries))

IndInv ==
    /\ StateTypes
    /\ queue \in UpToTwo(Requests)
    /\ active \in UpToTwo(Requests)
    /\ entries \in UpToTwo(Inputs)
    /\ Jobs
    /\ Counts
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
    /\ FatalStopsWork
    /\ FatalMeansClosed
    /\ QuiescentClean
    /\ JobCountReturned
    /\ Keyed => ActiveCoversNativeWork
    /\ StopMeansExited
    /\ NoUseAfterFree
    /\ UnloadMeansIdle
    /\ LoadedMeansRunning
=============================================================================
