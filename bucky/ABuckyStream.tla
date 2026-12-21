--------------------------- MODULE ABuckyStream ----------------------------
EXTENDS BuckyStream

\* Tie each deferred operation to the worker's position in the exit path.
\* The upper bounds alone would allow a worker still running after close.
IndInv ==
    /\ TypeOK
    /\ evClosed = (w \in {"exit2", "exit3", "done"})
    /\ (released = 1) = (w \in {"exit3", "done"})
    /\ doneClosed = (w = "done")
    /\ EventsClosedOnce
    /\ NoSendOnClosed
    /\ ErrorIsLast
    /\ ErrorThenClose
    /\ ReleasedOnce
    /\ DoneClosedOnce
    /\ ReleaseOrder
    /\ CloseWaitsForWorker
    /\ CloseOnce
    /\ StaleBounded
=============================================================================
