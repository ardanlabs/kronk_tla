--------------------------- MODULE ASpeechOutput ---------------------------
EXTENDS SpeechOutput

\* Focus the bounded search on a cancellation between the output read and
\* classification, followed by a second submission. Run one submitter at
\* a time. Only schedule existing Step transitions; do not prescribe the
\* engine's response to the error.
Submitting == {c \in Callers : pc[c] \in {"opAdd", "opChk", "chk", "lock", "enq"}}

ReadRace ==
    /\ Step
    /\ IF output = "failed"
       THEN IF cancelled[slotJob[cur]] THEN output' # output ELSE cancelled' # cancelled
       ELSE IF epc = "native" THEN output' # output
       ELSE IF epc = "visit" /\ queue = <<>>
       THEN IF Submitting = {} THEN \E c \in Callers : pc[c] = "idle" /\ pc'[c] # pc[c]
            ELSE \E c \in Submitting : pc'[c] # pc[c]
       ELSE epc' # epc

Safety ==
    /\ StateTypes /\ queue \in {<<>>} \cup {<<c>> : c \in Callers} /\ Len(queue) <= QueueCap
    /\ NoWorkAfterReturn /\ OutcomeJustified /\ NoNextNative
=============================================================================
