--------------------------- MODULE ABatchEngine ----------------------------
EXTENDS BatchEngine

\* @type: Set(Str);
NoJobs == {}

\* Finite sequence domains for ABatchEngine.cfg. Two distinct jobs can
\* wait, the stream holds one event, and a worker can inherit up to two
\* pending deltas followed by a terminal event. These are obligations of
\* the induction step, not restrictions on Next.
\* @type: (Set(Str)) => Set(Seq(Str));
Singles(S) == {<<>>} \cup {<<x>> : x \in S}

\* @type: Set(Seq(Str));
JobQueues == Singles(Jobs) \cup {<<j,k>> : j \in Jobs, k \in Jobs}

\* @type: Set(Seq(Str));
Deltas == {<<>>, <<"delta">>, <<"delta", "delta">>}

Buffers == Deltas \cup {Append(q, e) : q \in Deltas, e \in {"final", "err"}}

Domains ==
    /\ jpc \in [Jobs -> {"new", "prepare", "submit", "select", "queued", "pending", "slot", "closed"}]
    /\ cancelled \in [Jobs -> BOOLEAN]
    /\ ch \in [Jobs -> Singles(Events)]
    /\ pend \in [Jobs -> Deltas]
    /\ term \in [Jobs -> 0..1]
    /\ late \in [Jobs -> BOOLEAN]
    /\ closes \in [Jobs -> 0..1]
    /\ delta \in [Jobs -> 0..MaxDeltas]
    /\ resv \in [Jobs -> {"none", "held", "freed"}]
    /\ result \in [Jobs -> {"none", "ok", "cancel", "err"}]
    /\ streams \in 0..Cardinality(Jobs)
    /\ sjob \in [Slots -> Jobs \cup {NoJob}]
    /\ sactive \in [Slots -> BOOLEAN]
    /\ sphase \in [Slots -> {"idle", "prefill", "gen", "fin"}]
    /\ sdeliv \in [Slots -> BOOLEAN]
    /\ dfin \in [Slots -> {"none", "data", "ok", "err"}]
    /\ quar \in [Slots -> BOOLEAN]
    /\ resident \in [Slots -> Jobs \cup {NoJob}]
    /\ worker \in [Slots -> {"none", "run", "done"}]
    /\ wjob \in [Slots -> Jobs \cup {NoJob}]
    /\ wbuf \in [Slots -> Buffers]
    /\ derr \in [Slots -> {"none", "cancel", "shutdown"}]
    /\ epc \in {"top", "idle", "release", "fill", "stage", "commit", "failed",
                "drain", "exited"}
    /\ todo \in SUBSET Slots
    /\ requestQ \in Singles(Jobs)
    /\ pendingJobs \in JobQueues
    /\ fillQ \in JobQueues
    /\ assembling \in BOOLEAN
    /\ rows \in SUBSET (Slots \X Jobs)
    /\ wake \in BOOLEAN
    /\ stopped \in BOOLEAN
    /\ admClosed \in BOOLEAN
    /\ shutClosed \in BOOLEAN
    /\ spc \in {"run", "close", "lock", "wait", "done"}

\* Until a terminal event is delivered, only a parked worker can have
\* that event in its buffer. No other path can send for a parked job.
Delivery ==
    /\ \A j \in Jobs :
        /\ Len(pend[j]) <= delta[j]
        /\ jpc[j] # "slot" => ch[j] = <<>> /\ pend[j] = <<>>
        /\ jpc[j] \notin {"slot", "closed"} => term[j] = 0
        /\ jpc[j] = "closed" => closes[j] = (IF j \in EmptyPrompts THEN 0 ELSE 1)
        /\ result[j] = "ok" => jpc[j] = "closed"
    /\ \A s \in Slots : LET j == sjob[s] IN
        /\ j # NoJob => sactive[s] \/ sdeliv[s]
        /\ sactive[s] => term[j] = 0 /\ sphase[s] \in {"prefill", "gen"}
        /\ sphase[s] = "prefill" => pend[j] = <<>>
        /\ sdeliv[s] <=> worker[s] # "none"
        /\ sdeliv[s] =>
            /\ wjob[s] = j /\ pend[j] = <<>>
            /\ derr[s] = "cancel" => cancelled[j]
            /\ derr[s] = "shutdown" => stopped
            /\ worker[s] = "done" /\ derr[s] = "none" => wbuf[s] = <<>>
            /\ IF dfin[s] = "data"
               THEN /\ term[j] = 0 /\ wbuf[s] \in Deltas
                    /\ ~quar[s] /\ sphase[s] = "gen"
               ELSE /\ sphase[s] = "fin"
                    /\ IF wbuf[s] = <<>> THEN term[j] = 1
                       ELSE term[j] = 0 /\ wbuf[s] \notin Deltas

Pass ==
    /\ epc # "fill" => fillQ = <<>>
    /\ epc \in {"stage", "commit", "failed"} => \A s \in todo : sactive[s]
    /\ epc \notin {"stage", "commit", "failed"} => rows = {}
    /\ epc = "stage" => \A r \in rows : sactive[r[1]] /\ r[1] \notin todo
    /\ epc = "failed" => \A r \in rows :
           r[1] \notin todo => result[r[2]] \in {"err", "cancel"}
    /\ epc \in {"drain", "exited"} => shutClosed
    /\ spc # "run" \/ shutClosed => stopped
    /\ epc = "drain" => \A s \in Slots \ todo : sjob[s] = NoJob /\ resident[s] = NoJob

IndInv ==
    /\ Domains
    /\ Delivery
    /\ Pass
    /\ SlotOwnsOneJob /\ QueuedOnce /\ RowsMatchOwner
    /\ GenerationFirst /\ PrefillMatchesDecode /\ QuarantineHolds
    /\ IdleSlotIsClean /\ ResidentOnlyAfterSuccess /\ FailedDecodeFailsAll
    /\ ClosedOnce /\ NoSendAfterClose /\ WorkerMatchesSlot
    /\ OneTerminal /\ TerminalBeforeClose /\ SuccessWasDelivered
    /\ EmptyRejected
    /\ StreamsCounted /\ NothingHeldAtClose /\ QuiescentHoldsNothing
    /\ SubmitBarrier /\ StopLeavesNothing
    \* Only a failure that is not a rejected batch may end a slot without
    \* rows (ABatchEngineReject.cfg).
    /\ DecodeFatal \/ DecodeFailureSparesOthers
=============================================================================
