---------------------------- MODULE MCToolBatch ----------------------------
EXTENDS ToolBatch, TLC

\* One summary per completed workload. First samples are iteration numbers.
Report == PrintT([slots |-> width, mixedLimit |-> limit, reusePrefix |-> reuse,
                  firstSample |-> first, rounds |-> rounds, prefillRows |-> prefilled,
                  mixedRounds |-> mixed, fullWidthRounds |-> full])

Step == Next /\ (Done => Report)
Spec == Init /\ [][Step]_vars /\ WF_vars(ProcessBatch)
Completes == <>Done
NoSkippedGenerator == [][\A i \in Generating : output'[i] = output[i] + 1]_vars
=============================================================================
