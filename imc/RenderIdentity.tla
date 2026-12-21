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

VARIABLES
    \* @type: Int;
    clock,    \* distinct text in the stable prefix, e.g. strftime_now('%S')
    \* @type: Int;
    decoded   \* prefix represented by the worker's native chunks

RenderTypeOK ==
    /\ TypeOK
    /\ clock \in 1..MaxContent
    /\ decoded \in 0..MaxContent

\* prepareCacheAndPrompt (chat.go) and processIMCMediaTokenPlan
\* (caching_imc_media_tokens.go): take the branch where actual and stable
\* renders see the same second, with a nonempty text-only generation tail.
\* Thus the stable plan is content 1, the first ID assigned by PrepDone.
\* The job carries both imcPromptPlan and the stable document imcMediaCacheD.
Initial ==
    /\ Init
    /\ clock = 1
    /\ decoded = 0

\* Jinja's builtinStrftimeNow reads the wall clock at each render. Only
\* changes between the validated plan and worker render matter here.
Tick ==
    /\ job[J].pc = "queued"
    /\ clock < MaxContent
    /\ clock' = clock + 1
    /\ UNCHANGED <<vars, decoded>>

\* queueMediaSetup (batchgen_media_prepare.go) calls newIMCMediaPreparation
\* (caching_imc_media.go). It renders the document again before the batch
\* loop resumes. Collapse that render, tokenization and handoff into one step.
Worker ==
    /\ WriterStart(J)
    /\ decoded' = clock
    /\ UNCHANGED clock

\* advanceIMCMediaPreparation (batchgen_imc_prepare.go) commits the original
\* job.imcPromptPlan in PrepDone. But finishStartSlot (batchgen_slot_start.go)
\* extracts what advanceIMCMediaChunk actually decoded. Replace the base
\* SnapshotFill's assumption that these two sources are interchangeable.
Extract ==
    /\ job[J].pc = "snap"
    /\ ses' = [ses EXCEPT ![S].bytes = decoded]
    /\ job' = [job EXCEPT ![J].pc = "pub"]
    /\ UNCHANGED <<store, keys, next, loop, storage, clock, decoded>>

\* Publish uses the plan for the digest (caching_imc_hash.go). Stop there:
\* PublishedConsistent checks metadata, digest and bytes once visible.
Transition ==
    \/ Tick \/ Worker \/ Extract
    \/ /\ \/ PlanMiss(J, S) \/ ResetStores(J, TRUE) \/ ResetDone(J)
          \/ PrepDone(J) \/ SnapshotPrepare(J, TRUE) \/ Publish(J)
       /\ UNCHANGED <<clock, decoded>>
===========================================================================
