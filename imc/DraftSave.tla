----------------------------- MODULE DraftSave -----------------------------
(* Manual 20.6.1: a saved draft must be compatible with the saved target. *)
(* One working text session and one conversation key. Reuse J for serial  *)
(* requests with cacheable prefixes, matching render inputs and a tail.   *)
(* Each append strictly extends the last prefix, so content IDs also      *)
(* distinguish native end positions. No System cache, rollback, resident  *)
(* sequence shortcut, competing store writer or failed target transfers.  *)
(*                                                                       *)
(* Take the independent KV-only case (DFlash2, text prefill). A request  *)
(* can finish after one token without ever calling PlanGeneration.       *)
(* pendingH is empty even on success. Check the snapshot sent to storage, *)
(* not a store import, adoption of the wrong draft or generated output.   *)
EXTENDS IMCPublication

CONSTANTS
    \* @type: Str;
    J,
    \* @type: Str;
    S

ASSUME /\ Jobs = {J} /\ Sessions = {S} /\ MaxKeys = 1
       /\ Persistence = {TRUE} /\ ~RollbackPoints

VARIABLES
    \* @type: Int;
    live,       \* slot's accepted draft prefix at restore/preparation
    \* @type: Int;
    draft,      \* committed session.draftKVState, 0 if Len() = 0
    \* @type: Int;
    saved,      \* Draft in the stored revision, 0 if omitted
    \* @type: Bool;
    cancelled   \* request context cancelled during snapshotting

DraftTypeOK ==
    /\ TypeOK
    /\ live \in 0..MaxContent
    /\ draft \in 0..MaxContent
    /\ saved \in 0..MaxContent
    /\ cancelled \in BOOLEAN

Initial ==
    /\ Init
    /\ live = 0 /\ draft = 0 /\ saved = 0
    /\ cancelled = FALSE

\* processIMCTokenPlan: start with an empty store. Later requests may
\* extend or repeat the working prefix. Stop at the revision bound.
Plan ==
    /\ ses[S].rev < MaxRev
    /\ \/ next = 0 /\ PlanMiss(J, S)
       \/ PlanHit(J, S, "append") \/ PlanHit(J, S, "exact")

\* restoreDraftCheckpoint (speculation_checkpoint.go): DFlash2's
\* RestoreCheckpoint requires the restored KV to end at the target position.
\* Assume native cleanup succeeds on rejection. It clears the slot, not
\* the session store. An exact hit goes straight to generation: the skip
\* check in finishStartSlot (batchgen_slot_start.go) ignores draft status.
RestorePair ==
    /\ Restore(J, "ok")
    /\ live' = IF draft = job[J].bor THEN draft ELSE 0
    /\ UNCHANGED <<draft, saved, cancelled>>

\* DFlash2 AfterPrefill runs even for unsupported sampling. SynchronizeTarget
\* (internal/speculation/dflash2/sync.go) validates contiguous coverage and
\* advances it only after all chunks succeed. Assume successful capture and
\* injection for valid rows. A missing prefix disables the checkpoint.
\* imcCommitSession (caching_imc.go) resets the old draft for media only.
PrepareText ==
    /\ PrepDone(J)
    /\ live' = IF live = job[J].exp THEN ses'[S].meta ELSE 0
    /\ UNCHANGED <<draft, saved, cancelled>>

\* SnapshotFill has committed the target. The context can expire before
\* snapshotDraftCheckpoint reaches Prepare, even within one batch-loop turn.
Cancel ==
    /\ job[J].pc = "pub" /\ ~cancelled
    /\ cancelled' = TRUE
    /\ UNCHANGED <<vars, live, draft, saved>>

\* finishStartSlot passes context.WithoutCancel(job.ctx) to the working
\* session's snapshotDraftCheckpoint. Even after Cancel, either commit the
\* live draft or clear the store (unavailable state, short extract or other
\* failure runs the deferred Reset). The batch loop holds the reservation
\* through imcPublishSession, so no reader can see the intermediate bytes.
PublishPair ==
    /\ Publish(J)
    /\ draft' \in {0, live}
    /\ UNCHANGED <<live, saved, cancelled>>

\* A cancelled request releases its reservation without saving. On successful
\* delivery recordDelivery (batchgen_finish.go) calls imcSaveCompleted;
\* assume request encoding, size limits and I/O all succeed.
FinishCancelled ==
    /\ cancelled /\ GenFail(J)
    /\ cancelled' = FALSE /\ live' = 0
    /\ UNCHANGED <<draft, saved>>

\* imcSaveSnapshot (caching_imc_storage.go) includes any nonempty committed
\* draft. The reservation keeps both buffers stable through Store.Save.
Save ==
    /\ SaveEnd(J, "ok")
    /\ saved' = draft
    /\ live' = 0
    /\ UNCHANGED <<draft, cancelled>>

Transition ==
    \/ RestorePair \/ PrepareText \/ Cancel \/ PublishPair \/ FinishCancelled \/ Save
    \/ /\ \/ Plan \/ ImportFind(J) \/ ImportInstall(J)
          \/ ResetStores(J, TRUE) \/ ResetDone(J)
          \/ WriterStart(J) /\ (job[J].kind = "rebuild" \/ job'[J].pc = "restore")
          \/ SnapshotPrepare(J, TRUE) \/ SnapshotFill(J, TRUE)
          \/ ~cancelled /\ GenDone(J) /\ job'[J].pc = "saving"
       /\ UNCHANGED <<live, draft, saved, cancelled>>

\* A retry may see the published checkpoint even if the cancelled request
\* never saved it. Both RAM and storage permit a target-only checkpoint.
PublishedPair == Visible(S) => draft = 0 \/ draft = ses[S].dig
SavedPair == saved = 0 \/ saved = store[1].cont
=============================================================================
