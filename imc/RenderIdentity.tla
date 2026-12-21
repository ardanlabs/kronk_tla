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

\* Two possible clock strings and two possible media payloads. Encode each
\* pair as a distinct content ID for IMCPublication's metadata and bytes.
Content(text, media) == 2 * (text - 1) + media

VARIABLES
    \* @type: Int;
    clock,    \* distinct text in the stable prefix, e.g. strftime_now('%S')
    \* @type: Int;
    prompt,   \* job.imcMediaPrompt, with a fixed marker for one attachment
    \* @type: {text: Int, media: Int};
    plan,     \* job.imcPromptPlan: logical prefix and retained mediaBytes
    \* @type: Int;
    decoded   \* prefix represented by the worker's native chunks

RenderTypeOK ==
    /\ TypeOK
    /\ clock \in 1..2
    /\ prompt \in 1..2
    /\ plan \in [text : 1..2, media : 1..2]
    /\ decoded \in 0..MaxContent

\* prepareCacheAndPrompt (chat.go) and processIMCMediaTokenPlan
\* (caching_imc_media_tokens.go): take the branch where actual and stable
\* renders see the same second, with a nonempty text-only generation tail.
\* Keep the stable render alongside the plan built from it, not the document.
Initial ==
    /\ Init
    /\ clock \in 1..2
    /\ prompt = clock
    /\ \E m \in 1..2 : plan = [text |-> clock, media |-> m]
    /\ decoded = 0

\* Time can still advance between validation and worker setup.
Tick ==
    /\ job[J].pc = "queued"
    /\ clock < 2
    /\ clock' = clock + 1
    /\ UNCHANGED <<vars, prompt, plan, decoded>>

\* queueMediaSetup (batchgen_media_prepare.go) calls newIMCMediaPreparation
\* (caching_imc_media.go) with the saved prompt and the plan's mediaBytes.
\* Tokenization no longer calls createPrompt or reads the current clock.
Worker ==
    /\ WriterStart(J)
    /\ decoded' = Content(prompt, plan.media)
    /\ UNCHANGED <<clock, prompt, plan>>

\* advanceIMCMediaPreparation (batchgen_imc_prepare.go): specialize PrepDone
\* for one cold build. The plan supplies the ID, not the order of allocation.
CommitPlan ==
    /\ job[J].pc = "prep" /\ loop = NoJob
    /\ next' = Content(plan.text, plan.media)
    /\ ses' = [ses EXCEPT ![S].meta = next', ![S].dig = 0]
    /\ job' = [job EXCEPT ![J].pc = "committed"]
    /\ loop' = J
    /\ UNCHANGED <<store, keys, storage, clock, prompt, plan, decoded>>

\* finishStartSlot (batchgen_slot_start.go) extracts what advanceIMCMediaChunk
\* decoded, independently of the metadata committed above.
Extract ==
    /\ job[J].pc = "snap"
    /\ ses' = [ses EXCEPT ![S].bytes = decoded]
    /\ job' = [job EXCEPT ![J].pc = "pub"]
    /\ UNCHANGED <<store, keys, next, loop, storage, clock, prompt, plan, decoded>>

\* Publish uses the plan for the digest (caching_imc_hash.go). Stop there:
\* PublishedConsistent checks metadata, digest and bytes once visible.
Transition ==
    \/ Tick \/ Worker \/ CommitPlan \/ Extract
    \/ /\ \/ PlanMiss(J, S) \/ ResetStores(J, TRUE) \/ ResetDone(J)
          \/ SnapshotPrepare(J, TRUE) \/ Publish(J)
       /\ UNCHANGED <<clock, prompt, plan, decoded>>
===========================================================================
