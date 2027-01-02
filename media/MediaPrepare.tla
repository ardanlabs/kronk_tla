---------------------------- MODULE MediaPrepare ----------------------------
(***************************************************************************)
(* A model of the media preparation workers of the generation engine:     *)
(* sdk/kronk/model/batchgen_media_prepare.go (queueMediaSetup and its      *)
(* worker goroutine, mediaSetup.prepare, resumeMediaSetup, mediaSetup.free)*)
(* and the places in the batch engine that start, poll, consume and end    *)
(* them: startSlot (the per-request mtmd context, then queueMediaSetup)    *)
(* and applyIMCPromptBudget, continueStartSlot and startSlotMedia (the     *)
(* hand-over of the bitmaps and chunks, or of setup.media for an IMC       *)
(* build or append) in                                                     *)
(* batchgen_slot_start.go and batchgen_imc_prepare.go; hasRunnableSlots,   *)
(* releaseCanceledSlots and fillSlots in batchgen_schedule.go;             *)
(* processLoop, processBatch (beginBatch, admitBatch, the decode failure  *)
(* that calls finishSlot on every slot), submit, wake and stop in          *)
(* batchgen_engine.go; finishSlot and freeSlotResources in                 *)
(* batchgen_finish.go; drainSlots in batchgen_shutdown.go; and the part of *)
(* Model.Unload that frees the model and projector after stop returns.     *)
(* Manual section 20.5.3 states the rules for release and shutdown; the    *)
(* invariants at the end of this file are those rules.                     *)
(*                                                                         *)
(* Each action is one step that the Go code performs without another       *)
(* goroutine being able to observe a half-way state (one mutex section,    *)
(* one atomic operation, one channel operation).  The comment on each      *)
(* action names the Go code it stands for.  When that code changes,        *)
(* change the action with it.                                              *)
(*                                                                         *)
(* The protocol in one paragraph.  A media request gets a slot and a       *)
(* fresh mtmd context, and a worker goroutine decodes its media into       *)
(* bitmaps and tokenizes them into chunks.  Until the worker closes done,  *)
(* only the worker touches those and the mtmd context.  On IMC failure,    *)
(* newIMCMediaPreparation (caching_imc_media.go) frees its private objects *)
(* before returning; on success it gives them to setup. Before restore or  *)
(* hand-over, resumeMediaSetup checks the full physical size plus the tail.*)
(* An oversized IMC result is freed from setup, not by prefill. The loop   *)
(* never waits for a worker it does not have to: it looks at done without  *)
(* blocking (hasRunnableSlots, resumeMediaSetup), and the worker calls     *)
(* wake after done so an idle loop looks again.  A slot whose worker has   *)
(* not finished is skipped by releaseCanceledSlots and keeps its slot.     *)
(* Only two paths end such a slot: a failed decode that is not a rejected  *)
(* batch (failBatch calls finishSlot on every active slot) and drainSlots  *)
(* at stop.  A batch llama rejects (ret -1 or 1) ends only the slots with  *)
(* rows in it, and a preparing slot has none.  Both go through             *)
(* freeSlotResources, where mediaSetup.free calls cancel and then waits    *)
(* for done before it frees anything.                                      *)
(*                                                                         *)
(* Places where more than one Go statement is one step, and why that is   *)
(* safe:                                                                   *)
(*   - releaseCanceledSlots, resumeMediaSetup, fillSlots and the generation *)
(*     part of processBatch each run over every slot (or pending job) in   *)
(*     one step.  They run on the engine goroutine, read each job's        *)
(*     context and each worker's done once, and both only ever go from     *)
(*     open to closed.                                                     *)
(*   - finishSlot of a slot whose worker is done (or never ran) is one     *)
(*     step: freeSlotResources does not wait.  Where it can wait, the      *)
(*     cancel and the wait are two steps (FinishAll, then Join).           *)
(*   - submit and stop: stop's admissionMu barrier means that once         *)
(*     shutdownCh is closed no submit can still put a job on requestQ.     *)
(*   - Only the worker touches native objects until done is closed. Model  *)
(*     each native call as one step, then check ctx.Err separately so a   *)
(*     cancellation during tokenization can trigger private cleanup.      *)
(*                                                                         *)
(* Left out on purpose: text-only requests (no worker); the number of      *)
(* media items (one bitmap stands for all); plans rejected by startSlot   *)
(* before a worker is needed (including full exact IMC hits, whose size   *)
(* is known from the cache); IMC details after preparation                 *)
(* (the hand-over moves setup.media as startSlotMedia moves bitmaps and   *)
(* chunks); prefill, generation and delivery beyond "a running slot either *)
(* finishes or needs one more round"; parked delivery and finishPending    *)
(* (the MTP deferral), which only ever see slots whose worker is done;     *)
(* the release quarantine of fillSlots (batchReleased), which only stops a *)
(* slot being reused in the same pass (allowing it covers more); which    *)
(* free slot fillSlots picks (the lowest here); speculative decoding; IMC  *)
(* reservations; wall-clock time; and the context given to stop: when it   *)
(* ends, Unload returns early, frees nothing, and the loop goes on as      *)
(* modelled.  A job identity is used once.                                 *)
(*                                                                         *)
(* Also left out: the projection of one media chunk during prefill         *)
(* (Model.encodeMedia in batchgen_media_transfer.go).  Its mtmd.Batch      *)
(* borrows the slot's chunk and mtmd context.  stageMediaSlot,             *)
(* processIsolatedMediaChunk and advanceIMCMediaChunk make it on the       *)
(* engine goroutine and call encodedMedia.close in the same step, after    *)
(* the hand-over and before any finishSlot of that slot, so it is never    *)
(* held between two actions here and adds no owner to the rules below.     *)
(*                                                                         *)
(* Latency, not a rule: newMediaBitmap and tokenizeMedia are native calls  *)
(* that do not look at the context.  Where the loop must wait (Join, on a  *)
(* failed decode or in drainSlots), it waits for the call in progress to   *)
(* return, and so does every other slot.  finishSlotNow and drainSlots     *)
(* also wait for any decode already submitted (waitForPendingDecode).      *)
(*                                                                         *)
(* Run:  the command is at the top of MediaPrepare.cfg and                 *)
(* MediaPrepareLive.cfg                                                    *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
    \* @type: Set(Str);
    Jobs,            \* media requests submitted to one engine
    \* @type: Int;
    NSlots,          \* len(batchEngine.slots)
    \* @type: Int;
    MaxCancels,      \* how many clients may cancel in one run
    \* @type: Int;
    ContextWindow,   \* KV cells; at least one must remain for generation
    \* @type: Int;
    TailTokens,      \* nonempty text tail of an IMC media plan
    \* @type: Bool;
    CtxInitCanFail,  \* TRUE: mtmd.InitFromFile in startSlot may fail
    \* @type: Bool;
    PrepareCanFail,  \* TRUE: newMediaBitmap or tokenizeMedia may fail
    \* @type: Bool;
    StartCanFail,    \* TRUE: continueStartSlot may fail, before or after the hand-over
    \* @type: Bool;
    DecodeCanFail,   \* TRUE: the decode in processBatch may fail
    \* @type: Str;
    NoJob

ASSUME /\ NSlots \in Nat \ {0}
       /\ MaxCancels \in Nat
       /\ TailTokens > 0 /\ ContextWindow > TailTokens + 1
       /\ CtxInitCanFail \in BOOLEAN
       /\ PrepareCanFail \in BOOLEAN
       /\ StartCanFail \in BOOLEAN
       /\ DecodeCanFail \in BOOLEAN
       /\ NoJob \notin Jobs

VARIABLES
    \* @type: Str -> Str;
    jpc,          \* jpc[j]: where job j is
    \* @type: Str -> Bool;
    cancelled,    \* cancelled[j]: the client's context is done
    \* @type: Str -> Str;
    res,          \* res[j]: how the job ended
    \* @type: Str -> Int;
    gen,          \* gen[j]: generation rounds j has taken
    \* @type: Str -> Str;
    wpc,          \* wpc[j]: where j's worker is
    \* @type: Str -> Bool;
    werr,         \* werr[j]: setup.err is set
    \* @type: Str -> Bool;
    setupCancel,  \* setupCancel[j]: setup.cancel has been called
    \* @type: Str -> Int;
    physical,     \* setup.media.totalPhysicalTokens; zero without an IMC result
    \* @type: Str -> Set(Str);
    allocated,    \* allocated[j]: every resource ever created for j
    \* @type: Str -> (Str -> Set(Str));
    held,         \* held[j][r]: private to the IMC worker, in setup or in the slot
    \* @type: Str -> (Str -> Int);
    localFree,    \* localFree[j][r]: frees by the IMC worker on error
    \* @type: Str -> (Str -> Int);
    nfree,        \* nfree[j][r]: frees by the engine (setup or slot)
    \* @type: Str -> Str;
    ctxSt,        \* ctxSt[j]: j's per-request mtmd context
    \* @type: Str -> Int;
    ctxFree,      \* ctxFree[j]: how often it was freed
    \* @type: Int -> Str;
    sjob,         \* sjob[k]: the job of slot k (active iff not NoJob)
    \* @type: Int -> Str;
    ms,           \* "checked" between resumeMediaSetup and continueStartSlot
    \* @type: Seq(Str);
    queue,        \* batchEngine.requestQ
    \* @type: Seq(Str);
    pending,      \* batchEngine.pendingJobs
    \* @type: Bool;
    wakeTok,      \* a value is in wakeCh (capacity one)
    \* @type: Bool;
    shut,         \* shutdownCh is closed
    \* @type: Str;
    epc,          \* where processLoop is; "exited" also means loopDone is closed
    \* @type: Int;
    cur,          \* the slot a finishSlot-on-every-slot pass is at
    \* @type: Str;
    mode,         \* that pass: after a failed decode, or drainSlots
    \* @type: Bool;
    modelFreed    \* Model.Unload has freed the model and projector

jobVars  == <<jpc, cancelled, res, gen>>
workVars == <<wpc, werr, setupCancel>>
resVars  == <<physical, allocated, held, localFree, nfree, ctxSt, ctxFree>>
\* @type: <<Int -> Str, Int -> Str>>;
slotVars == <<sjob, ms>>
engVars  == <<queue, pending, wakeTok, shut, epc, cur, mode, modelFreed>>

vars == <<jobVars, workVars, resVars, slotVars, engVars>>

Slots == 1..NSlots

\* The resources a worker makes: bitmaps and the input chunks.
Kinds == {"bitmap", "chunks"}
Resources == Kinds \cup {"context"}

\* @type: (Seq(Str)) => Set(Str);
Range(s) == {s[i] : i \in DOMAIN s}

\* setup.done is closed.
Done(j) == wpc[j] \in {"wake", "exited"}

\* The worker may still touch its resources and the mtmd context.
Touching(j) == wpc[j] \in {"bitmap", "tokenize", "result", "cleanup", "close"}

\* The context the worker sees: derived from the job's.
CtxDone(j) == cancelled[j] \/ setupCancel[j]

\* The worker tokenizes the entire stable render, not just the appended
\* part or the M-RoPE logical positions. Represent both sides of the gate:
\* room for one output token, or no room once the text tail is added.
PhysicalSizes == {ContextWindow - TailTokens - 1, ContextWindow - TailTokens}

\* Apalache checks a finite set of queues instead of the infinite Seq.
StateTypes ==
    /\ jpc \in [Jobs -> {"idle", "queued", "pending", "slot", "done"}]
    /\ cancelled \in [Jobs -> BOOLEAN]
    /\ res \in [Jobs -> {"none", "ok", "err", "cancel", "shutdown"}]
    /\ gen \in [Jobs -> 0..1]
    /\ wpc \in [Jobs -> {"none", "bitmap", "tokenize", "result", "cleanup", "close", "wake", "exited"}]
    /\ werr \in [Jobs -> BOOLEAN]
    /\ setupCancel \in [Jobs -> BOOLEAN]
    /\ physical \in [Jobs -> PhysicalSizes \cup {0}]
    /\ allocated \in [Jobs -> SUBSET Resources]
    /\ held \in [Jobs -> [Kinds -> SUBSET {"worker", "setup", "slot"}]]
    /\ localFree \in [Jobs -> [Kinds -> Nat]]
    /\ nfree \in [Jobs -> [Kinds -> Nat]]
    /\ ctxSt \in [Jobs -> {"none", "live", "freed"}]
    /\ ctxFree \in [Jobs -> Nat]
    /\ sjob \in [Slots -> Jobs \cup {NoJob}]
    /\ ms \in [Slots -> {"nil", "unready", "checked", "ready"}]
    /\ wakeTok \in BOOLEAN
    /\ shut \in BOOLEAN
    /\ epc \in {"top", "arm", "idle", "release", "resume", "continue", "fill", "decode",
                "finAll", "join", "drain", "drainQ", "exited"}
    /\ cur \in Slots
    /\ mode \in {"decode", "drain"}
    /\ modelFreed \in BOOLEAN

TypeOK == StateTypes /\ queue \in Seq(Jobs) /\ pending \in Seq(Jobs)

Init ==
    /\ jpc = [j \in Jobs |-> "idle"]
    /\ cancelled = [j \in Jobs |-> FALSE]
    /\ res = [j \in Jobs |-> "none"]
    /\ gen = [j \in Jobs |-> 0]
    /\ wpc = [j \in Jobs |-> "none"]
    /\ werr = [j \in Jobs |-> FALSE]
    /\ setupCancel = [j \in Jobs |-> FALSE]
    /\ physical = [j \in Jobs |-> 0]
    /\ allocated = [j \in Jobs |-> {}]
    /\ held = [j \in Jobs |-> [r \in Kinds |-> {}]]
    /\ localFree = [j \in Jobs |-> [r \in Kinds |-> 0]]
    /\ nfree = [j \in Jobs |-> [r \in Kinds |-> 0]]
    /\ ctxSt = [j \in Jobs |-> "none"]
    /\ ctxFree = [j \in Jobs |-> 0]
    /\ sjob = [k \in Slots |-> NoJob]
    /\ ms = [k \in Slots |-> "nil"]
    /\ queue = <<>>
    /\ pending = <<>>
    /\ wakeTok = FALSE
    /\ shut = FALSE
    /\ epc = "top"
    /\ cur = 1
    /\ mode = "decode"
    /\ modelFreed = FALSE

-----------------------------------------------------------------------------
(* What finishSlot does to a set of slots F whose workers are done:       *)
(* freeSlotResources (mediaSetup.free: cancel, the wait on done, free what *)
(* setup still holds; then free what the slot holds; then mtmd.Free of the *)
(* slot's context), the result, and the slot is free again.  h is what is  *)
(* held after any hand-over in the same step.  The caller sets sjob, ms.   *)

\* @type: (Set(Int), Int -> Str, Str -> (Str -> Set(Str))) => Bool;
ReleaseSlots(F, why, h) ==
    LET JF == {sjob[k] : k \in F}
        Of(j) == CHOOSE k \in F : sjob[k] = j
    IN  /\ held' = [j \in Jobs |-> IF j \in JF THEN [r \in Kinds |-> {}] ELSE h[j]]
        /\ physical' = [j \in Jobs |-> IF j \in JF THEN 0 ELSE physical[j]]
        /\ UNCHANGED <<allocated, localFree>>
        /\ nfree' = [j \in Jobs |->
                       IF j \in JF THEN [r \in Kinds |-> nfree[j][r] + Cardinality(h[j][r] \cap {"setup", "slot"})]
                       ELSE nfree[j]]
        /\ ctxFree' = [j \in Jobs |->
                         IF j \in JF /\ ctxSt[j] # "none" THEN ctxFree[j] + 1 ELSE ctxFree[j]]
        /\ ctxSt' = [j \in Jobs |-> IF j \in JF /\ ctxSt[j] # "none" THEN "freed" ELSE ctxSt[j]]
        /\ setupCancel' = [j \in Jobs |-> setupCancel[j] \/ j \in JF]
        /\ res' = [j \in Jobs |-> IF j \in JF THEN why[Of(j)] ELSE res[j]]
        /\ jpc' = [j \in Jobs |-> IF j \in JF THEN "done" ELSE jpc[j]]

\* startSlotMedia: s.bitmaps, setup.bitmaps = setup.bitmaps, nil, and the
\* same for the chunks (or setup.media for an IMC media build), for the
\* jobs in J.
\* @type: (Str -> (Str -> Set(Str)), Set(Str)) => (Str -> (Str -> Set(Str)));
HandOver(h, J) ==
    [j \in Jobs |-> IF j \in J
                    THEN [r \in Kinds |-> IF "setup" \in h[j][r]
                                          THEN (h[j][r] \ {"setup"}) \cup {"slot"}
                                          ELSE h[j][r]]
                    ELSE h[j]]

ClearSlots(F) ==
    /\ sjob' = [k \in Slots |-> IF k \in F THEN NoJob ELSE sjob[k]]
    /\ ms' = [k \in Slots |-> IF k \in F THEN "nil" ELSE ms[k]]

-----------------------------------------------------------------------------
(* The client. *)

\* submit: the job goes on requestQ, or is refused once stop has begun.
Submit(j) ==
    /\ jpc[j] = "idle"
    /\ IF shut
       THEN jpc' = [jpc EXCEPT ![j] = "done"] /\ res' = [res EXCEPT ![j] = "shutdown"]
            /\ UNCHANGED queue
       ELSE jpc' = [jpc EXCEPT ![j] = "queued"] /\ queue' = Append(queue, j)
            /\ UNCHANGED res
    /\ UNCHANGED <<cancelled, gen, workVars, resVars, slotVars, pending, wakeTok,
                   shut, epc, cur, mode, modelFreed>>

\* The client's context ends.
Cancel(j) ==
    /\ jpc[j] \in {"queued", "pending", "slot"}
    /\ ~cancelled[j]
    /\ Cardinality({x \in Jobs : cancelled[x]}) < MaxCancels
    /\ cancelled' = [cancelled EXCEPT ![j] = TRUE]
    /\ UNCHANGED <<jpc, res, gen, workVars, resVars, slotVars, engVars>>

\* batchEngine.stop: close admissionCh, wait out submitters, close
\* shutdownCh.
Stop ==
    /\ ~shut
    /\ shut' = TRUE
    /\ UNCHANGED <<jobVars, workVars, resVars, slotVars, queue, pending, wakeTok,
                   epc, cur, mode, modelFreed>>

\* Model.Unload, after batchEngine.stop returned nil (loopDone is closed):
\* the model, the projector and the contexts are freed.
UnloadFree ==
    /\ epc = "exited"
    /\ ~modelFreed
    /\ modelFreed' = TRUE
    /\ UNCHANGED <<jobVars, workVars, resVars, slotVars, queue, pending, wakeTok,
                   shut, epc, cur, mode>>

-----------------------------------------------------------------------------
(* The worker goroutine of queueMediaSetup, running mediaSetup.prepare. *)

\* ctx.Err(), then newMediaBitmap (native). Ordinary preparation writes
\* directly to setup; newIMCMediaPreparation builds a private result.
WBitmap(j) ==
    /\ wpc[j] = "bitmap"
    /\ IF CtxDone(j)
       THEN /\ werr' = [werr EXCEPT ![j] = TRUE]
            /\ wpc' = [wpc EXCEPT ![j] = "close"]
            /\ UNCHANGED <<allocated, held>>
       ELSE \/ /\ allocated' = [allocated EXCEPT ![j] = @ \cup {"bitmap"}]
               /\ \E owner \in {"worker", "setup"} : held' = [held EXCEPT ![j]["bitmap"] = {owner}]
               /\ wpc' = [wpc EXCEPT ![j] = "tokenize"]
               /\ UNCHANGED werr
            \/ /\ PrepareCanFail
               /\ werr' = [werr EXCEPT ![j] = TRUE]
               /\ wpc' = [wpc EXCEPT ![j] = "close"]
               /\ UNCHANGED <<allocated, held>>
    /\ UNCHANGED <<jobVars, setupCancel, physical, localFree, nfree, ctxSt, ctxFree, slotVars, engVars>>

\* ctx.Err(), InputChunksInit and tokenizeMedia (native). The chunk list
\* belongs to the same owner as the bitmap until preparation succeeds.
WTokenize(j) ==
    /\ wpc[j] = "tokenize"
    /\ IF CtxDone(j)
       THEN /\ werr' = [werr EXCEPT ![j] = TRUE]
            /\ UNCHANGED <<allocated, held>>
       ELSE /\ allocated' = [allocated EXCEPT ![j] = @ \cup {"chunks"}]
            /\ held' = [held EXCEPT ![j]["chunks"] = held[j]["bitmap"]]
            /\ \/ UNCHANGED werr
               \/ PrepareCanFail /\ werr' = [werr EXCEPT ![j] = TRUE]
    /\ wpc' = [wpc EXCEPT ![j] = "result"]
    /\ UNCHANGED <<jobVars, setupCancel, physical, localFree, nfree, ctxSt, ctxFree, slotVars, engVars>>

\* The last ctx.Err() and the return to queueMediaSetup. A successful IMC
\* result hands its private resources and physical token count to setup.
WResult(j) ==
    LET imc == "worker" \in held[j]["bitmap"]
    IN  /\ wpc[j] = "result"
        /\ IF werr[j] \/ CtxDone(j)
           THEN /\ werr' = [werr EXCEPT ![j] = TRUE]
                /\ wpc' = [wpc EXCEPT ![j] = IF imc THEN "cleanup" ELSE "close"]
                /\ UNCHANGED <<held, physical>>
           ELSE /\ wpc' = [wpc EXCEPT ![j] = "close"]
                /\ held' = [held EXCEPT ![j] = [r \in Kinds |-> {"setup"}]]
                /\ \E size \in (IF imc THEN PhysicalSizes ELSE {0}) :
                       physical' = [physical EXCEPT ![j] = size]
                /\ UNCHANGED werr
        /\ UNCHANGED <<jobVars, setupCancel, allocated, localFree, nfree, ctxSt, ctxFree, slotVars, engVars>>

\* newIMCMediaPreparation's deferred p.free() on error, before close(done).
\* No private pointer escapes to setup; the slot still owns the context.
WCleanup(j) ==
    /\ wpc[j] = "cleanup"
    /\ localFree' = [localFree EXCEPT ![j] = [r \in Kinds |->
                         localFree[j][r] + (IF "worker" \in held[j][r] THEN 1 ELSE 0)]]
    /\ held' = [held EXCEPT ![j] = [r \in Kinds |-> held[j][r] \ {"worker"}]]
    /\ wpc' = [wpc EXCEPT ![j] = "close"]
    /\ UNCHANGED <<jobVars, werr, setupCancel, physical, allocated, nfree, ctxSt, ctxFree, slotVars, engVars>>

\* The deferred close(setup.done).
WClose(j) ==
    /\ wpc[j] = "close"
    /\ wpc' = [wpc EXCEPT ![j] = "wake"]
    /\ UNCHANGED <<jobVars, werr, setupCancel, resVars, slotVars, engVars>>

\* The deferred e.wake(): a non-blocking send on wakeCh (capacity one).
WWake(j) ==
    /\ wpc[j] = "wake"
    /\ wakeTok' = TRUE
    /\ wpc' = [wpc EXCEPT ![j] = "exited"]
    /\ UNCHANGED <<jobVars, werr, setupCancel, resVars, slotVars, queue, pending,
                   shut, epc, cur, mode, modelFreed>>

-----------------------------------------------------------------------------
(* The engine goroutine: batchEngine.processLoop. *)

\* hasRunnableSlots.
Runnable ==
    \/ \E k \in Slots : sjob[k] # NoJob /\
                        (ms[k] = "ready" \/ (ms[k] = "unready" /\ Done(sjob[k])))
    \/ (\E k \in Slots : sjob[k] = NoJob) /\ pending # <<>>
    \/ \E j \in Range(pending) : cancelled[j]

\* The top of the loop: the select over shutdownCh with a default, then
\* hasRunnableSlots() || len(requestQ) > 0.
Top ==
    /\ epc = "top"
    /\ epc' = IF shut THEN "drain"
              ELSE IF Runnable \/ queue # <<>> THEN "release"
              ELSE "arm"
    /\ UNCHANGED <<jobVars, workVars, resVars, slotVars, queue, pending, wakeTok,
                   shut, cur, mode, modelFreed>>

\* Between hasRunnableSlots and the idle select: context.AfterFunc for each
\* pending job.  A worker can close done and call wake in this gap; the
\* value waits in wakeCh.
Arm ==
    /\ epc = "arm"
    /\ epc' = "idle"
    /\ UNCHANGED <<jobVars, workVars, resVars, slotVars, queue, pending, wakeTok,
                   shut, cur, mode, modelFreed>>

\* The idle select over shutdownCh, requestQ and wakeCh.  The AfterFunc
\* registered for each pending job sends on wakeCh when its context ends.
Idle ==
    /\ epc = "idle"
    /\ \/ /\ shut
          /\ UNCHANGED <<jpc, queue, pending, wakeTok>>
       \/ /\ queue # <<>>
          /\ pending' = Append(pending, Head(queue))
          /\ jpc' = [jpc EXCEPT ![Head(queue)] = "pending"]
          /\ queue' = Tail(queue)
          /\ UNCHANGED wakeTok
       \/ /\ wakeTok
          /\ wakeTok' = FALSE
          /\ UNCHANGED <<jpc, queue, pending>>
       \/ /\ \E j \in Range(pending) : cancelled[j]
          /\ UNCHANGED <<jpc, queue, pending, wakeTok>>
    /\ epc' = "top"
    /\ UNCHANGED <<cancelled, res, gen, workVars, resVars, slotVars, shut, cur,
                   mode, modelFreed>>

\* processBatch, beginBatch: releaseCanceledSlots.  A slot whose worker has
\* not been seen done is skipped.
ReleaseCanceled ==
    LET F == {k \in Slots : sjob[k] # NoJob /\ ms[k] = "ready" /\ cancelled[sjob[k]]}
    IN  /\ epc = "release"
        /\ ReleaseSlots(F, [k \in F |-> "cancel"], held)
        /\ ClearSlots(F)
        /\ epc' = "resume"
        /\ UNCHANGED <<cancelled, gen, wpc, werr, queue, pending, wakeTok, shut,
                       cur, mode, modelFreed>>

\* resumeMediaSetup observes done, checks cancellation and worker error,
\* then applies the IMC budget before any restore in continueStartSlot.
\* Ordinary preparation has no setup.media and checks its budget later.
ResumeMediaSetup ==
    LET R == {k \in Slots : sjob[k] # NoJob /\ ms[k] = "unready" /\ Done(sjob[k])}
        reject(j) == cancelled[j] \/ werr[j] \/
                     (physical[j] # 0 /\ physical[j] + TailTokens >= ContextWindow)
        F == {k \in R : reject(sjob[k])}
    IN  /\ epc = "resume"
        /\ ReleaseSlots(F, [k \in F |-> IF cancelled[sjob[k]] THEN "cancel" ELSE "err"], held)
        /\ sjob' = [k \in Slots |-> IF k \in F THEN NoJob ELSE sjob[k]]
        /\ ms' = [k \in Slots |-> IF k \in F THEN "nil"
                                  ELSE IF k \in R THEN "checked" ELSE ms[k]]
        /\ epc' = IF R = F THEN "fill" ELSE "continue"
        /\ UNCHANGED <<cancelled, gen, wpc, werr, queue, pending, wakeTok, shut,
                       cur, mode, modelFreed>>

\* continueStartSlot: "early" fails before transfer (waitForPendingDecode,
\* IMC restore), "late" afterwards (e.g. the ordinary startSlotMedia budget).
StartOutcomes == {"ok"} \cup (IF StartCanFail THEN {"early", "late"} ELSE {})

ContinueStartSlot ==
    LET R == {k \in Slots : ms[k] = "checked"}
    IN  /\ epc = "continue"
        /\ \E choice \in [R -> StartOutcomes] :
             LET F  == {k \in R : choice[k] # "ok"}
                 TJ == {sjob[k] : k \in {x \in R : choice[x] # "early"}}
             IN  /\ ReleaseSlots(F, [k \in F |-> "err"], HandOver(held, TJ))
                 /\ sjob' = [k \in Slots |-> IF k \in F THEN NoJob ELSE sjob[k]]
                 /\ ms' = [k \in Slots |-> IF k \in F THEN "nil"
                                           ELSE IF k \in R THEN "ready" ELSE ms[k]]
        /\ epc' = "fill"
        /\ UNCHANGED <<cancelled, gen, wpc, werr, queue, pending, wakeTok, shut,
                       cur, mode, modelFreed>>

\* fillSlots, the assign loop: match the nth non-cancelled job to the
\* nth free slot in slot order. The remaining jobs wait in FIFO order.
Assign(p, free) ==
    LET live == SelectSeq(p, LAMBDA j : ~cancelled[j])
        rank(k) == Cardinality({s \in free : s <= k})
        used == {k \in free : rank(k) <= Len(live)}
    IN  [rem |-> SubSeq(live, Cardinality(used) + 1, Len(live)),
         m   |-> {<<live[rank(k)], k>> : k \in used}]

\* processBatch, admitBatch: fillSlots.  Every job on requestQ moves to
\* pendingJobs; then startSlot for each job that gets a slot: the
\* per-request mtmd context (mtmd.InitFromFile may fail: finishSlot, which
\* has nothing to free but the slot), then queueMediaSetup starts the worker.
FillSlots ==
    LET P  == pending \o queue
        R  == Assign(P, {k \in Slots : sjob[k] = NoJob})
        AJ == {a[1] : a \in R.m}
        CJ == {j \in Range(P) : cancelled[j]}
    IN  /\ epc = "fill"
        /\ \E bad \in (IF CtxInitCanFail THEN SUBSET AJ ELSE {{}}) :
             LET ok == {a \in R.m : a[1] \notin bad}
                 OkSlots == {a[2] : a \in ok}
                 JobAt(k) == (CHOOSE a \in ok : a[2] = k)[1]
             IN  /\ sjob' = [k \in Slots |-> IF k \in OkSlots THEN JobAt(k) ELSE sjob[k]]
                 /\ ms' = [k \in Slots |-> IF k \in OkSlots THEN "unready" ELSE ms[k]]
                 /\ wpc' = [j \in Jobs |-> IF j \in AJ \ bad THEN "bitmap" ELSE wpc[j]]
                 /\ ctxSt' = [j \in Jobs |-> IF j \in AJ \ bad THEN "live" ELSE ctxSt[j]]
                 /\ allocated' = [j \in Jobs |-> IF j \in AJ \ bad THEN allocated[j] \cup {"context"}
                                                 ELSE allocated[j]]
                 /\ jpc' = [j \in Jobs |->
                              IF j \in AJ \ bad THEN "slot"
                              ELSE IF j \in bad \cup CJ THEN "done"
                              ELSE IF j \in Range(R.rem) THEN "pending"
                              ELSE jpc[j]]
                 /\ res' = [j \in Jobs |->
                              IF j \in bad THEN "err"
                              ELSE IF j \in CJ THEN "cancel"
                              ELSE res[j]]
        /\ pending' = R.rem
        /\ queue' = <<>>
        /\ epc' = "decode"
        /\ UNCHANGED <<cancelled, gen, werr, setupCancel, physical, held, localFree, nfree, ctxFree,
                       wakeTok, shut, cur, mode, modelFreed>>

\* processBatch after admission: stageGeneration (a cancelled job is
\* finished) and the decode of the running slots.  On success each running
\* slot finishes or needs one more round.  A batch llama rejects ends the
\* running slots, which are the ones with rows in it (failBatch, batchOnly);
\* any other failed decode calls finishSlot on every slot, preparing ones
\* included.  With no rows staged nothing is decoded.
Decode ==
    LET Run == {k \in Slots : sjob[k] # NoJob /\ ms[k] = "ready"}
    IN  /\ epc = "decode"
        /\ IF Run = {}
           THEN /\ epc' = "top"
                /\ UNCHANGED <<jpc, res, gen, setupCancel, resVars, slotVars, cur, mode>>
           ELSE \/ \E more \in SUBSET {k \in Run : gen[sjob[k]] = 0 /\ ~cancelled[sjob[k]]} :
                     LET F == Run \ more
                     IN  /\ ReleaseSlots(F, [k \in F |-> IF cancelled[sjob[k]] THEN "cancel" ELSE "ok"],
                                         held)
                         /\ ClearSlots(F)
                         /\ gen' = [j \in Jobs |-> IF \E k \in more : sjob[k] = j THEN 1 ELSE gen[j]]
                         /\ epc' = "top"
                         /\ UNCHANGED <<cur, mode>>
                \/ /\ DecodeCanFail
                   /\ ReleaseSlots(Run, [k \in Run |-> "err"], held)
                   /\ ClearSlots(Run)
                   /\ epc' = "top"
                   /\ UNCHANGED <<gen, cur, mode>>
                \/ /\ DecodeCanFail
                   /\ epc' = "finAll"
                   /\ mode' = "decode"
                   /\ cur' = 1
                   /\ UNCHANGED <<jpc, res, gen, setupCancel, resVars, slotVars>>
        /\ UNCHANGED <<cancelled, wpc, werr, queue, pending, wakeTok, shut, modelFreed>>

\* drainSlots, first loop: setup.cancel() for every active slot.
Drain ==
    /\ epc = "drain"
    /\ setupCancel' = [j \in Jobs |-> setupCancel[j] \/
                          \E k \in Slots : sjob[k] = j /\ ms[k] # "nil"]
    /\ epc' = "finAll"
    /\ mode' = "drain"
    /\ cur' = 1
    /\ UNCHANGED <<jobVars, wpc, werr, resVars, slotVars, queue, pending, wakeTok,
                   shut, modelFreed>>

FinishWhy == IF mode = "drain" THEN "shutdown" ELSE "err"

NextSlot ==
    IF cur < NSlots
    THEN cur' = cur + 1 /\ epc' = "finAll"
    ELSE cur' = 1 /\ epc' = IF mode = "decode" THEN "top" ELSE "drainQ"

\* finishSlot on slot cur, in the loop after a failed decode or in
\* drainSlots.  If its worker may still run, mediaSetup.free calls cancel
\* and the loop waits (Join).
FinishAll ==
    LET j == sjob[cur]
    IN  /\ epc = "finAll"
        /\ IF j = NoJob
           THEN /\ NextSlot
                /\ UNCHANGED <<jpc, res, setupCancel, resVars, slotVars>>
           ELSE IF ms[cur] = "unready"
           THEN /\ setupCancel' = [setupCancel EXCEPT ![j] = TRUE]
                /\ epc' = "join"
                /\ UNCHANGED <<jpc, res, resVars, slotVars, cur>>
           ELSE /\ ReleaseSlots({cur}, [k \in {cur} |-> FinishWhy], held)
                /\ ClearSlots({cur})
                /\ NextSlot
        /\ UNCHANGED <<cancelled, gen, wpc, werr, queue, pending, wakeTok, shut,
                       mode, modelFreed>>

\* mediaSetup.free: <-p.done returns; the rest of finishSlot.
Join ==
    /\ epc = "join"
    /\ Done(sjob[cur])
    /\ ReleaseSlots({cur}, [k \in {cur} |-> FinishWhy], held)
    /\ ClearSlots({cur})
    /\ NextSlot
    /\ UNCHANGED <<cancelled, gen, wpc, werr, queue, pending, wakeTok, shut, mode,
                   modelFreed>>

\* drainSlots, the end: fail pendingJobs and what is left on requestQ;
\* processLoop returns and closes loopDone.
DrainQueue ==
    LET J == Range(pending) \cup Range(queue)
    IN  /\ epc = "drainQ"
        /\ jpc' = [j \in Jobs |-> IF j \in J THEN "done" ELSE jpc[j]]
        /\ res' = [j \in Jobs |-> IF j \in J THEN "shutdown" ELSE res[j]]
        /\ pending' = <<>>
        /\ queue' = <<>>
        /\ epc' = "exited"
        /\ UNCHANGED <<cancelled, gen, workVars, resVars, slotVars, wakeTok, shut,
                       cur, mode, modelFreed>>

-----------------------------------------------------------------------------
WorkerStep(j) == WBitmap(j) \/ WTokenize(j) \/ WResult(j) \/ WCleanup(j) \/ WClose(j) \/ WWake(j)

LoopStep ==
    \/ Top \/ Arm \/ Idle \/ ReleaseCanceled \/ ResumeMediaSetup \/ ContinueStartSlot \/ FillSlots
    \/ Decode \/ Drain \/ FinishAll \/ Join \/ DrainQueue

Next ==
    \/ \E j \in Jobs : Submit(j) \/ Cancel(j) \/ WorkerStep(j)
    \/ LoopStep
    \/ Stop \/ UnloadFree

\* Code that has started keeps running; a native call returns.  New jobs,
\* cancellation and stop are up to the environment.
Fairness ==
    /\ \A j \in Jobs : WF_vars(WorkerStep(j))
    /\ WF_vars(LoopStep)

Spec == Init /\ [][Next]_vars /\ Fairness

-----------------------------------------------------------------------------
(* Safety.  Each of these must hold in every reachable state. *)

\* Rule 1.  The engine must join done before any free. Only the worker may
\* release private resources early, after failure and before closing done.
NoFreeWhileTouching ==
    \A j \in Jobs :
        Touching(j) => /\ \A r \in Kinds :
                              /\ nfree[j][r] = 0
                              /\ localFree[j][r] > 0 => werr[j] /\ wpc[j] = "close" /\ held[j][r] = {}
                       /\ ctxSt[j] = "live"
                       /\ ctxFree[j] = 0
                       /\ ~modelFreed

\* Rule 2.  A slot whose worker may still run is neither released nor
\* reused: it holds that job and its mediaSetup is not marked ready.
SlotHeldWhileWorking ==
    \A j \in Jobs :
        Touching(j) => \E k \in Slots : sjob[k] = j /\ ms[k] = "unready"

\* The loop marks a setup ready only after it has seen done.
ReadyMeansDone ==
    \A k \in Slots : ms[k] \in {"checked", "ready"} => Done(sjob[k])

\* Only a successful result may reach restore. The IMC prefix must still
\* leave space for the entire tail and at least one output. Both resources
\* stay in setup until transferred together to the slot.
HandoffSafe ==
    \A k \in Slots : ms[k] \in {"checked", "ready"} =>
        LET j == sjob[k] IN
        /\ ~werr[j]
        /\ physical[j] # 0 => ContextWindow - physical[j] > TailTokens
        /\ \A r \in Kinds : held[j][r] = (IF ms[k] = "checked" THEN {"setup"} ELSE {"slot"})

\* Rule 3.  Each resource has one owner at a time and is freed at most once.
OneOwner ==
    \A j \in Jobs : \A r \in Kinds :
        /\ Cardinality(held[j][r]) <= 1
        /\ "worker" \in held[j][r] => wpc[j] \in {"tokenize", "result", "cleanup"}

\* Job identities are single-use, so each resource is allocated zero or
\* one time. Dropping a pointer is not a free, and hand-over is not an allocation.
AllocCount(j, r) == IF r \in allocated[j] THEN 1 ELSE 0
FreeCount(j, r) == IF r = "context" THEN ctxFree[j] ELSE localFree[j][r] + nfree[j][r]

NoDoubleFree ==
    \A j \in Jobs : \A r \in Resources : FreeCount(j, r) <= AllocCount(j, r)

\* Rule 3.  20.5.3: "Release each owned permit, counter, reservation and
\* worker exactly once, including early errors."  A job that has ended has
\* a joined worker (if it had one) and holds nothing: every bitmap, chunk
\* list and mtmd context it had was freed.
EndedMeansReleased ==
    \A j \in Jobs :
        jpc[j] = "done" => /\ wpc[j] \in {"none", "wake", "exited"}
                           /\ \A r \in Kinds : held[j][r] = {}
                           /\ ctxSt[j] # "live"
                           /\ \A r \in Resources : FreeCount(j, r) = AllocCount(j, r)

\* A slot holds at most one job, and a job in a slot is in exactly one.
SlotsConsistent ==
    /\ \A k \in Slots : sjob[k] # NoJob => jpc[sjob[k]] = "slot" /\ ms[k] # "nil"
    /\ \A k \in Slots : sjob[k] = NoJob => ms[k] = "nil"
    /\ \A j \in Jobs : jpc[j] = "slot" => Cardinality({k \in Slots : sjob[k] = j}) = 1

\* When the loop is gone every slot is free, every worker has closed done,
\* and nothing waits on the queue.
ExitClean ==
    epc = "exited" =>
        /\ \A k \in Slots : sjob[k] = NoJob
        /\ \A j \in Jobs : ~Touching(j)
        /\ queue = <<>> /\ pending = <<>>

-----------------------------------------------------------------------------
(* Liveness.  Checked under Fairness. *)

\* Rule 3.  Every started worker is joined and its job ends.
WorkerJoined ==
    \A j \in Jobs : wpc[j] = "bitmap" ~> (wpc[j] = "exited" /\ jpc[j] = "done")

\* Every submitted job ends, on every path.
JobEnds ==
    \A j \in Jobs : jpc[j] \in {"queued", "pending", "slot"} ~> jpc[j] = "done"

\* Rule 4.  The loop is never blocked forever waiting on a worker.
JoinEnds == epc = "join" ~> epc # "join"

\* Once stop has begun, the loop exits (stop returns nil if its context
\* lasts).
StopEnds == shut ~> epc = "exited"
=============================================================================
