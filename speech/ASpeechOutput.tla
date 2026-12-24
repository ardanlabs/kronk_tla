--------------------------- MODULE ASpeechOutput ---------------------------
EXTENDS SpeechOutput

\* Cancel after the failed read, then queue a second job before the loop
\* processes the error. Even with correct shutdown the second job reaches
\* the queue. Only schedule existing Step transitions.
Submitting == {c \in Callers : pc[c] \in {"opAdd", "opChk", "chk", "lock", "enq"}}

SubmitOne ==
    IF Submitting = {} THEN \E c \in Callers : pc[c] = "idle" /\ pc'[c] # pc[c]
    ELSE \E c \in Submitting : pc'[c] # pc[c]

ReadRace ==
    /\ Step
    /\ IF output = "failed"
       THEN IF ~cancelled[slotJob[cur]] THEN cancelled' # cancelled
            ELSE IF queue = <<>> THEN SubmitOne ELSE output' # output
       ELSE IF epc = "native" THEN output' # output
       ELSE IF epc = "visit" /\ queue = <<>> THEN SubmitOne
       ELSE IF epc = "wg" /\ submitters > 0 THEN submitters' < submitters
       ELSE epc' # epc

Safety ==
    /\ StateTypes /\ queue \in {<<>>} \cup {<<c>> : c \in Callers} /\ Len(queue) <= QueueCap
    /\ NoWorkAfterReturn /\ OutcomeJustified /\ NoNextNative
=============================================================================
