----------------------------- MODULE ToolBatch -----------------------------
\* Text-only coding sessions, one per occupied slot. Each step is one
\* successful processBatch iteration, not one GPU call or a unit of time.
\* Unlike BatchEngine, count actual rows and retain the IMC owner across
\* iterations. No speculation, media, cancellation, slow readers, System or
\* rollback boundaries. A tool returns by the next fillSlots and reacquires
\* its previous slot. No other clients compete for it. See manual 4.4, 5,
\* 20.5.4 and sdk/kronk/model/batchgen_{engine,imc_prepare,prefill_text}.go.
EXTENDS Integers, FiniteSets

CONSTANTS
    \* @type: Set(Int);
    Widths,
    \* @type: Set(Int);
    MixedLimits

Slots == 1..4
Base == 2048
TailRows == 16
ASSUME /\ Widths \subseteq Slots /\ Widths # {}
       /\ MixedLimits # {} /\ \A n \in MixedLimits : TailRows <= n /\ n <= Base

\* Synthetic token counts after rendering. Two tool calls (96 and 160
\* output tokens) then 384 tokens of code. Each new stable prefix includes
\* the previous generation tail, assistant turn and formatted tool result.
Cold(i) == 10240 + (i - 1) * 1024
FirstCall == 96
SecondCall == FirstCall + 160
Total == SecondCall + 384
AppendOne == TailRows + 96 + 512
AppendTwo == TailRows + 160 + 2048

VARIABLES
    \* @type: Int;
    width,
    \* @type: Int;
    limit,
    \* @type: Bool;
    reuse,     \* exact stable prefix hit vs a full IMC rebuild on both returns
    \* @type: Int;
    cursor,
    \* @type: Int -> Int;
    left,      \* stable IMC tokens still to decode
    \* @type: Int -> Int;
    output,    \* cumulative output, including the two tool calls
    \* @type: Int -> Int;
    first,     \* iteration of first sample, zero for unused slots
    \* @type: Int;
    rounds,
    \* @type: Int;
    prefilled, \* IMC rows plus generation tails, excluding output rows
    \* @type: Int;
    mixed,     \* iterations doing IMC work alongside existing generators
    \* @type: Int;
    full       \* iterations producing one sample for every client

vars == <<width, limit, reuse, cursor, left, output, first, rounds, prefilled, mixed, full>>

Init ==
    /\ width \in Widths /\ limit \in MixedLimits /\ reuse \in BOOLEAN
    /\ cursor = 1
    /\ left = [i \in Slots |-> IF i <= width THEN Cold(i) ELSE 0]
    /\ output = [i \in Slots |-> 0]
    /\ first = [i \in Slots |-> 0]
    /\ rounds = 0 /\ prefilled = 0 /\ mixed = 0 /\ full = 0

Preparing == {i \in Slots : left[i] > 0}
Generating == {i \in Slots : i <= width /\ left[i] = 0 /\ output[i] < Total}
Done == Preparing = {} /\ Generating = {}

\* nextIMCPreparationSlot scans forward with wraparound. Unoccupied slots
\* never participate. Only a completed prefix advances imcPrepNext.
At(offset) == IF cursor + offset > 4 THEN cursor + offset - 4 ELSE cursor + offset
Owner == IF cursor \in Preparing THEN cursor
         ELSE IF At(1) \in Preparing THEN At(1)
         ELSE IF At(2) \in Preparing THEN At(2)
         ELSE IF At(3) \in Preparing THEN At(3) ELSE 0
Budget == IF Generating = {} THEN Base ELSE limit
Chunk == IF Owner = 0 THEN 0 ELSE IF left[Owner] < Budget THEN left[Owner] ELSE Budget

\* finishStartSlot makes the short tail available to stageTextPrefill in
\* this same iteration. It always fits beside the stageGeneration rows.
Finishing == {i \in Preparing : i = Owner /\ left[i] = Chunk}
Sampling == Generating \cup Finishing

\* Only charge a new prompt on the transition that emits a tool call's
\* final token. A waiting slot at that same output count must not restart.
Remaining(i) ==
    CASE i \in Sampling /\ output[i] + 1 = FirstCall ->
            AppendOne + (IF reuse THEN 0 ELSE Cold(i))
      [] i \in Sampling /\ output[i] + 1 = SecondCall ->
            AppendTwo + (IF reuse THEN 0 ELSE Cold(i) + AppendOne)
      [] i = Owner -> left[i] - Chunk
      [] OTHER -> left[i]

ProcessBatch ==
    /\ ~Done
    /\ cursor' = IF Owner = 0 THEN cursor ELSE IF Finishing = {} THEN Owner
                 ELSE IF Owner = width THEN 1 ELSE Owner + 1
    /\ left' = [i \in Slots |-> Remaining(i)]
    /\ output' = [i \in Slots |-> IF i \in Sampling THEN output[i] + 1 ELSE output[i]]
    /\ first' = [i \in Slots |-> IF i \in Finishing /\ output[i] = 0 THEN rounds + 1 ELSE first[i]]
    /\ rounds' = rounds + 1
    /\ prefilled' = prefilled + Chunk + TailRows * Cardinality(Finishing)
    /\ mixed' = IF Chunk > 0 /\ Generating # {} THEN mixed + 1 ELSE mixed
    /\ full' = IF Cardinality(Sampling) = width THEN full + 1 ELSE full
    /\ UNCHANGED <<width, limit, reuse>>

Next == ProcessBatch \/ (Done /\ UNCHANGED vars)

\* IMC is a separate submission. GenerationBatchSizes reserves one row
\* per slot on top of the shared text capacity for ordinary decoding.
RowsFit ==
    /\ Chunk <= Budget /\ (Preparing # {} => Chunk > 0)
    /\ Cardinality(Generating) + TailRows * Cardinality(Finishing) <= Base + width
    /\ \A i \in Slots : left[i] >= 0 /\ 0 <= output[i] /\ output[i] <= Total

\* Independent total: cold + two extensions, or three complete histories.
Work(i) == IF i > width THEN 0 ELSE 3 * TailRows +
           IF reuse THEN Cold(i) + AppendOne + AppendTwo
           ELSE 3 * Cold(i) + 2 * AppendOne + AppendTwo
AllWork == Done =>
    /\ prefilled = Work(1) + Work(2) + Work(3) + Work(4)
    /\ \A i \in Slots : IF i <= width THEN output[i] = Total /\ first[i] > 0
                         ELSE output[i] = 0 /\ first[i] = 0
=============================================================================
