-------------------------- MODULE AIMCSystemPool --------------------------
EXTENDS IMCSystemPool

\* Strengthen the safety rules for induction. A queued restore already
\* holds its pin; a queued build has not yet reserved an entry.
JobOwnership ==
    \A j \in Jobs :
        LET r == job[j]
        IN  /\ unloaded => r.pc = "idle"
            /\ r.pc = "idle" => r = IdleJob
            /\ r.pc # "idle" => r.pre \in Prefixes
            /\ r.pc = "queued" /\ ~r.pinned => r.kind = "build" /\ r.ent = NoEntry
            /\ r.pinned => r.ent \in Entries
            /\ r.pc \in BuildPCs =>
                /\ r.kind = "build"
                /\ r.ent \in Entries
                /\ ent[r.ent].btok = r.pre

\* A builder excludes publication of its prefix elsewhere. Once the
\* target commits, its bytes match the identity that BuildPublish exposes.
PublicationReady ==
    /\ \A e, f \in Entries :
           ent[e].building /\ Visible(f) => ent[e].btok # ent[f].tok
    /\ \A j \in Jobs :
           job[j].pc \in {"bdraft", "bpub"} => ent[job[j].ent].bytes = job[j].pre

\* The draft bytes a build is about to publish are absent or its own.
\* Without an independent draft KV no build writes draft bytes at all.
DraftReady ==
    /\ \A j \in Jobs :
           job[j].pc = "bpub"
           => ent[job[j].ent].draft \in {NoPrefix, job[j].pre}
    /\ ~DraftKV => /\ \A j \in Jobs : job[j].pc # "bdraft"
                   /\ \A e \in Entries : ent[e].draft = NoPrefix

\* An abort has emptied both stores before it clears the marker.
AbortClean ==
    \A j \in Jobs :
        job[j].pc = "abort2"
        => /\ ent[job[j].ent].bytes = NoPrefix
           /\ ent[job[j].ent].draft = NoPrefix

Safety ==
    /\ JobOwnership
    /\ PublicationReady
    /\ DraftReady
    /\ AbortClean
    /\ VisibleComplete
    /\ PinnedProtected
    /\ PinnedStable
    /\ PinsCounted
    /\ RestoreOwnsPin
    /\ ClosedUnowned
    /\ MarkerOwned
    /\ MarkerClean
    /\ OneBuilderPerPrefix
    /\ NoDuplicatePrefix
    /\ IdleEntryWhole
    /\ EmptyEntryClean
    /\ DraftPaired

\* Check Init => IndInv, then IndInit /\ Next => IndInv' together with
\* the two action invariants ImmutableStep and PinnedUnchangedStep.
IndInv == TypeOK /\ Safety

\* IndInit is IndInv with TypeOK generated one field at a time. This
\* avoids enumerating whole record sets and putting a nonconstant range
\* inside a record set. PinsCounted implies the bound on the pin count.
IndInit ==
    /\ \E tok, btok, bytes, draft \in [Entries -> Content],
          building \in [Entries -> BOOLEAN], pins \in [Entries -> Int] :
          ent = [e \in Entries |->
                 [tok |-> tok[e], btok |-> btok[e], bytes |-> bytes[e],
                  draft |-> draft[e], building |-> building[e], pins |-> pins[e]]]
    /\ \E pc \in [Jobs -> PCs], kind \in [Jobs -> Kinds],
          pre \in [Jobs -> Content], entry \in [Jobs -> Entries \cup {NoEntry}],
          pinned, cancelled \in [Jobs -> BOOLEAN] :
          job = [j \in Jobs |->
                 [pc |-> pc[j], kind |-> kind[j], pre |-> pre[j], ent |-> entry[j],
                  pinned |-> pinned[j], cancelled |-> cancelled[j]]]
    /\ loop \in Jobs \cup {NoJob}
    /\ unloaded \in BOOLEAN
    /\ Safety
=============================================================================
