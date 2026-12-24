--------------------------- MODULE AMediaPrepare ---------------------------
EXTENDS MediaPrepare

\* MediaPrepare.cfg has three single-use jobs. The length bound, like the
\* queue contents and order, must be preserved by the real Next relation.
Queues == {<<>>} \cup {<<a>> : a \in Jobs}
                 \cup {<<a,b>> : a,b \in Jobs}
                 \cup {<<a,b,c>> : a,b,c \in Jobs}

QueueState ==
    /\ Cardinality(Range(queue)) = Len(queue)
    /\ Cardinality(Range(pending)) = Len(pending)
    /\ \A j \in Jobs :
        /\ (jpc[j] = "queued") = (j \in Range(queue))
        /\ (jpc[j] = "pending") = (j \in Range(pending))

\* Each allocation is either still owned or has been released. In
\* particular a worker entering tokenize cannot already own chunks.
ResourcesAccounted ==
    \A j \in Jobs :
        /\ \A r \in Kinds : AllocCount(j,r) = FreeCount(j,r) + Cardinality(held[j][r])
        /\ AllocCount(j,"context") = ctxFree[j] + (IF ctxSt[j] = "live" THEN 1 ELSE 0)
        /\ (ctxSt[j] = "live") = (jpc[j] = "slot")
        /\ jpc[j] \in {"idle", "queued", "pending"} => wpc[j] = "none" /\ allocated[j] = {}
        /\ wpc[j] = "bitmap" => allocated[j] = {"context"}
        /\ wpc[j] = "tokenize" => allocated[j] = {"context", "bitmap"}
        /\ wpc[j] = "result" =>
            /\ ~werr[j] => allocated[j] = Resources
            /\ "chunks" \in allocated[j] => held[j]["chunks"] = held[j]["bitmap"]
        /\ wpc[j] = "cleanup" => werr[j]
        /\ wpc[j] \in {"close", "wake", "exited"} /\ ~werr[j] /\
           (\E k \in Slots : sjob[k] = j /\ ms[k] = "unready") =>
              \A r \in Kinds : held[j][r] = {"setup"}

DrainState ==
    /\ epc \in {"finAll", "join"} => \A k \in Slots : k < cur => sjob[k] = NoJob
    /\ epc = "join" => sjob[cur] # NoJob /\ setupCancel[sjob[cur]]
    /\ epc = "drainQ" => \A k \in Slots : sjob[k] = NoJob
    /\ epc = "exited" => shut
    /\ epc \in {"drain", "drainQ"} \/ mode = "drain" => shut
    /\ modelFreed => epc = "exited"

IndInv ==
    /\ queue \in Queues /\ pending \in Queues
    /\ localFree \in [Jobs -> [Kinds -> 0..1]]
    /\ nfree \in [Jobs -> [Kinds -> 0..1]]
    /\ StateTypes
    /\ NoFreeWhileTouching /\ SlotHeldWhileWorking /\ ReadyMeansDone /\ HandoffSafe
    /\ OneOwner /\ NoDoubleFree /\ EndedMeansReleased /\ SlotsConsistent /\ ExitClean
    /\ QueueState /\ ResourcesAccounted /\ DrainState
=============================================================================
