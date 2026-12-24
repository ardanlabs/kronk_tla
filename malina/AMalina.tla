------------------------------ MODULE AMalina -------------------------------
EXTENDS Malina

\* Handoff gives the worker an empty result slot. Before WStart, the caller
\* can leave early only by setting rstop; Release may then precede WStart.
WorkerOwnsRequest ==
    \A w \in Workers :
        LET r == wreq[w] IN
        /\ (r \in Requests) <=> (wpc[w] = "start" \/ w \in Serving)
        /\ r \in Requests => slot[r] = "empty"
        /\ wpc[w] = "start" =>
            /\ ~rstart[r]
            /\ pc[r] = "wait" \/ (rstop[r] /\ pc[r] \in {"dec", "rel", "idle"})

\* A caller can switch from wait to block only for a started request.
\* Its worker either still has the request or has already sent the result.
RequestState ==
    \A r \in Requests :
        /\ pc[r] \in {"idle", "check", "admit", "count", "send"} =>
            ~rstart[r] /\ slot[r] = "empty"
        /\ pc[r] = "wait" /\ rstart[r] =>
            slot[r] = "full" \/ \E w \in Serving : wreq[w] = r

\* Workers exit only through WUnload. The native gate excludes all runs
\* while freeing a context, and closure prevents any later start.
WorkerCleanup ==
    \A w \in Workers :
        /\ wpc[w] = "psend" => poisoned
        /\ wpc[w] \in {"unload", "exited"} => closed
        /\ wpc[w] = "exited" => unloaded[w]
        /\ unloaded[w] => Running = {}

\* Prove the safety rules of Malina.cfg and their supporting facts together
\* from Init and across one unrestricted Next step from any IndInv state.
IndInv ==
    /\ TypeOK
    /\ CapacityRespected
    /\ PermitsMatchHolders
    /\ CounterMatchesCounted
    /\ NoAdmissionAfterClose
    /\ EvictionSparesActiveWork
    /\ QuiescentClean
    /\ OneWorkerPerRequest
    /\ CancelledWaiterNotRun
    /\ CallerWaitsForNative
    /\ OneResultPerRequest
    /\ StartedMeansServed
    /\ ClosedMeansStopped
    /\ PoisonedMeansClosed
    /\ NoUseAfterUnload
    /\ DoneMeansUnloaded
    /\ UnloadOkMeansFreed
    /\ WorkerOwnsRequest
    /\ RequestState
    /\ WorkerCleanup
=============================================================================
