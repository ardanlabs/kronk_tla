-------------------------- MODULE RenderIdentity --------------------------
(* One cold media build, no System prefix, store or existing anchor.      *)
(* Manual 20.6.1-2: the native snapshot must represent the advertised     *)
(* stable plan. Content numbers identify rendered prefixes, not literal   *)
(* tokens or KV bytes. Assume successful setup, decode and extraction.    *)
(* This checks publication, not a subsequent hit or generated output.     *)
EXTENDS IMCPublication

CONSTANTS
    \* @type: Str;
    J,
    \* @type: Str;
    S

ASSUME /\ Jobs = {J} /\ Sessions = {S}
       /\ Persistence = {FALSE} /\ ~RollbackPoints
       /\ MaxContent = 4

\* Two distinct attachments, each rendered exactly once. The first tag
\* identifies their order. Combine it with the clock string for a content ID.
Content(text, media) == 2 * (text - 1) + media

VARIABLES
    \* @type: Int;
    clock,    \* distinct text in the stable prefix, e.g. strftime_now('%S')
    \* @type: {text: Int, first: Int, last: Int, full: Bool};
    input,    \* raw stable render, tag order and physical budget outcome
    \* @type: Int;
    prompt,   \* job.imcMediaPrompt after trimming the generation suffix
    \* @type: {text: Int, media: Int};
    plan,     \* job.imcPromptPlan: logical prefix and retained mediaBytes
    \* @type: Int;
    decoded   \* prefix represented by the worker's native chunks

RenderTypeOK ==
    /\ TypeOK
    /\ clock \in 1..2
    /\ input \in [text : 1..4, first : 1..2, last : 1..2, full : BOOLEAN]
    /\ prompt \in 1..2
    /\ plan \in [text : 1..2, media : 0..2]
    /\ decoded \in 0..MaxContent

\* prepareCacheAndPrompt: actual and stable renders see the same second.
\* bindRenderedMedia consumes tags in render order, not document order. A
\* repeated tag leaves the other missing and fails before a reservation.
\* In processIMCMediaTokenPlan the profile suffix (encoded by adding 2) is
\* trimmed before building the plan and retaining the worker's prompt. The
\* complete render has a nonempty text-only tail after the stable prefix.
Initial ==
    /\ Init
    /\ clock \in 1..2
    /\ input \in [text : {clock, clock + 2}, first : 1..2, last : 1..2, full : BOOLEAN]
    /\ prompt = IF input.text > 2 THEN input.text - 2 ELSE input.text
    /\ plan = [text |-> prompt, media |-> IF input.first = input.last THEN 0 ELSE input.first]
    /\ decoded = 0

\* The bytes and metadata could agree on the same wrong order or suffix.
\* Check independently against the tags and text before worker setup.
ValidatedPlan ==
    /\ input.text \in {plan.text, plan.text + 2}
    /\ IF input.first = input.last THEN job[J].pc = "idle" ELSE plan.media = input.first

\* resumeMediaSetup must reject a full prompt (physical KV cells plus the
\* tail fill the context), releasing the reservation before any prefill.
BudgetBeforePrefill ==
    input.full /\ decoded # 0 => job[J].pc = "idle" /\ ~ses[S].reserved /\ ses[S].meta = 0

\* Time can still advance between validation and worker setup.
Tick ==
    /\ job[J].pc = "queued"
    /\ clock < 2
    /\ clock' = clock + 1
    /\ UNCHANGED <<vars, input, prompt, plan, decoded>>

\* queueMediaSetup (batchgen_media_prepare.go) calls newIMCMediaPreparation
\* (caching_imc_media.go) with the saved prompt and the plan's mediaBytes.
\* Tokenization no longer calls createPrompt or reads the current clock.
Worker ==
    /\ IF input.full THEN Abandon(J) ELSE WriterStart(J)
    /\ decoded' = Content(prompt, plan.media)
    /\ UNCHANGED <<clock, input, prompt, plan>>

\* advanceIMCMediaPreparation (batchgen_imc_prepare.go): specialize PrepDone
\* for one cold build. The plan supplies the ID, not the order of allocation.
CommitPlan ==
    /\ job[J].pc = "prep" /\ loop = NoJob
    /\ next' = Content(plan.text, plan.media)
    /\ ses' = [ses EXCEPT ![S].meta = next', ![S].dig = 0]
    /\ job' = [job EXCEPT ![J].pc = "committed"]
    /\ loop' = J
    /\ UNCHANGED <<store, keys, storage, clock, input, prompt, plan, decoded>>

\* finishStartSlot (batchgen_slot_start.go) extracts what advanceIMCMediaChunk
\* decoded, independently of the metadata committed above.
Extract ==
    /\ job[J].pc = "snap"
    /\ ses' = [ses EXCEPT ![S].bytes = decoded]
    /\ job' = [job EXCEPT ![J].pc = "pub"]
    /\ UNCHANGED <<store, keys, next, loop, storage, clock, input, prompt, plan, decoded>>

\* Publish uses the plan for the digest (caching_imc_hash.go). Stop there:
\* PublishedConsistent checks metadata, digest and bytes once visible.
Transition ==
    \/ Tick \/ Worker \/ CommitPlan \/ Extract
    \/ /\ \/ plan.media # 0 /\ decoded = 0 /\ PlanMiss(J, S)
          \/ ResetStores(J, TRUE) \/ ResetDone(J)
          \/ SnapshotPrepare(J, TRUE) \/ Publish(J)
       /\ UNCHANGED <<clock, input, prompt, plan, decoded>>
===========================================================================
