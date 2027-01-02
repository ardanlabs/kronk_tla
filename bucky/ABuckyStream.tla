--------------------------- MODULE ABuckyStream ----------------------------
EXTENDS BuckyStream

\* Where the worker is once it has left the loop in run.
Exiting == w \in {"exit1", "exit2", "exit3", "done"}

\* Tie each deferred operation to the worker's position in the exit path.
\* The upper bounds alone would allow a worker still running after close.
\* The second half is for the code since Kronk #1377 (Before1377 = FALSE,
\* as in BuckyStream.cfg): what the worker is busy with while a Reset
\* waits, and that nothing is fed once the worker has drained for Close.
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
    \* What the worker decodes or emits for.
    /\ w = "decode" => job # "none"
    /\ w = "emit" => (\/ (pend = "error" /\ failed)
                      \/ (pend = "final" /\ job \in {"commit", "reset", "flush"})
                      \/ (pend = "resetEv" /\ job = "reset"))
    /\ w \in {"reset2", "reset3"} => job = "reset"
    \* A Reset the worker took is answered or still being worked on.
    /\ p = "rwait" => (rdone \/ (job = "reset" /\ w \in {"decode", "emit", "reset2", "reset3"}))
    /\ (job = "reset" /\ w = "emit" /\ pend = "error") => rdone
    /\ ResetAnswered
    \* The drain before a Reset leaves nothing queued from before it.
    /\ inStale = 0
    /\ ~bufStale
    /\ ResetIsolatesAudio
    /\ ResetNilMeansApplied
    \* The final flush is the only way out of the loop without a failure.
    \* After its drain Feed refuses, so nothing is queued behind it.
    /\ w = "closing" => closeReq
    /\ Exiting => (failed \/ job = "flush")
    /\ job = "flush" => (w \in {"decode", "emit"} \/ Exiting)
    /\ job = "flush" => (closeReq /\ p # "feed" /\ inQ = 0)
    /\ NoAudioLeftBehind
=============================================================================
