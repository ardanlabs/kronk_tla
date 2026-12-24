---------------------------- MODULE SpeechOutput ----------------------------
(* Both Step implementations return readMonoOutput's StepResult directly. *)
(* Hold the loop between the failed read and processLoop's fatal check    *)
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

\* readMonoOutput sets Fatal on read and validation errors. Cancellation
\* can still win at finish or run, but not before processLoop sees Fatal.
Classify ==
    /\ output = "failed"
    /\ CompleteStep("fatal")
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
