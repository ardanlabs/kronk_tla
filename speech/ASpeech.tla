------------------------------- MODULE ASpeech -------------------------------
EXTENDS Speech

\* Speech.cfg has two queue positions. Include this bound in the invariant
\* so that both Init and every Next step must establish it.
Queues == {<<>>} \cup {<<c>> : c \in Callers}
                 \cup {<<c, d>> : c, d \in Callers}

Ownership ==
    /\ Cardinality(Range(queue)) = Len(queue)
    /\ \A c \in Callers :
        /\ Cardinality({k \in Slots : slotJob[k] = c}) <= 1
        /\ c \in SlotJobs => claimer[c] = "loop" /\ sends[c] = 0
        /\ claimer[c] = "caller" => pc[c] \in {"ret", "done"}
        /\ c \in Range(queue) =>
              /\ sends[c] = 0
              /\ \/ claimer[c] = "none" /\ pc[c] \in Enqueued
                 \/ claimer[c] = "caller"
        /\ pc[c] \notin Enqueued \cup {"ret", "done"} =>
              claimer[c] = "none" /\ sends[c] = 0

\* Idle can take a job directly into slot 1 only after an empty pass.
LoopState ==
    /\ epc \in {"top", "idle"} => cur = 1
    /\ epc = "visit" /\ ~act => \A k \in Slots : k < cur => slotJob[k] = NoJob
    /\ epc = "idle" => SlotJobs = {}
    /\ epc \in {"check", "native"} => slotJob[cur] # NoJob
    /\ epc \in {"wg", "exited"} => ~accepting
    /\ epc = "exited" => submitters = 0

UnloadState ==
    /\ unloaded = (upc # "idle")
    /\ freed = (upc = "done")
    /\ upc = "free" => \A c \in Callers : pc[c] \notin InRun

IndInv ==
    /\ queue \in Queues
    /\ Len(queue) <= QueueCap
    /\ StateTypes
    /\ NoWorkAfterReturn /\ ClaimedNeverStarted /\ NoLostJob /\ LostClaimIsOwned
    /\ ExitAnswersAll /\ OneResultPerJob /\ SubmittersMatch /\ StreamsMatch
    /\ OutcomeJustified /\ StopMeansExited /\ NoUseAfterFree /\ LoadedMeansRunning
    /\ Ownership /\ LoopState /\ UnloadState
=============================================================================
