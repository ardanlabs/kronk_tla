---------------------------- MODULE SpeechOutput ----------------------------
(* NonAutoregressive.Step checks ctx.Err() after readMonoOutput returns,   *)
(* before deciding whether the error is fatal. Hold the loop at that point *)
(* while the callers can still cancel or enqueue another job. No explicit  *)
(* unload or reset failure is needed. One slot makes reuse observable.     *)
EXTENDS Speech

VARIABLE
    \* @type: Str;
    output
Initial == Init /\ output = "none"

ReadError ==
    /\ epc = "native" /\ output = "none"
    /\ ~cancelled[slotJob[cur]]
    /\ output' = "failed"
    /\ UNCHANGED vars

\* An ordinary error finishes the request without closing admission.
Classify ==
    /\ output = "failed"
    /\ CompleteStep(IF cancelled[slotJob[cur]] THEN "err" ELSE "fatal")
    /\ output' = "processed"

Step ==
    \/ ReadError \/ Classify
    \/ /\ \E c \in Callers : Start(c) \/ CallStep(c) \/ Cancel(c)
       /\ UNCHANGED output
    \/ /\ output # "failed" /\ LoopStep
       /\ UNCHANGED output

\* The first caller can see cancellation. A failed output read must still
\* stop the runtime before any subsequent job begins native work.
NoNextNative == output = "processed" => epc # "native"
=============================================================================
