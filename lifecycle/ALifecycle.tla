---------------------------- MODULE ALifecycle ----------------------------
EXTENDS Lifecycle

\* Exactly one owner: a load, its rejected handle or a published ticket.
\* While a handle is out of the cache, its callback owns that ticket up
\* to and including the step after the native free, before EvictRelease.
Ownership ==
    /\ Cardinality(reserved) <= Budget
    /\ \A k \in Keys :
         /\ (k \in reserved) <=> (lpc[k] = "load" \/ rejected[k] # NoH \/ k \in tickets)
         /\ rejected[k] # NoH => lpc[k] \in {"none", "begin", "retry"}
         /\ lpc[k] \in {"reserve", "evwait", "budget", "budgetwait", "load"} => k \notin tickets
         /\ lpc[k] = "retire" /\ lwatch[k] = "released" => k \notin tickets
         /\ cache[k] # NoH => hkey[cache[k]] = k
         /\ LET callbacks == {h \in Handles : hkey[h] = k /\ evc[h] # "none"}
            IN Cardinality(callbacks) + (IF cache[k] = NoH THEN 0 ELSE 1)
               = (IF k \in tickets THEN 1 ELSE 0)
    /\ shut = (spc # "run")
    /\ spc \in {"items", "ok", "err"} => InFlight = {}
    /\ spc = "items" => \A k \in Keys : rejected[k] = NoH

PoolOwns(h) == evc[h] # "none" \/ cache[hkey[h]] = h

\* Handle numbers are never reused. An interrupted unload leaves a native
\* model, either still private to the pool or restored for another eviction.
Lifetime ==
    \A h \in Handles :
        /\ (hst[h] # "none") <=> (h < nextH)
        /\ h < nextH => hkey[h] \in Keys
        /\ evc[h] \in {"queued", "unload"} => hst[h] \in {"live", "failed"}
        /\ (evc[h] = "model") <=> (hst[h] = "marked")
        /\ evc[h] = "release" => hst[h] = "freed"
        /\ Alive(h) => PoolOwns(h) \/ rejected[hkey[h]] = h

\* Even after cancellation, the forwarder pins the permit until ModelFinish.
Requests ==
    \A c \in Clients :
        /\ hh[c] < nextH
        /\ pc[c] = "idle" => ~cancelled[c]
        /\ pc[c] \in {"sf", "result", "sf2", "result2"} => key[c] \in Keys
        /\ pc[c] \in {"have", "wait", "check", "run", "stream", "drain"}
           => hh[c] \in Handles
        /\ NativeWork(c) => PoolOwns(hh[c]) /\ hkey[hh[c]] \in reserved
        /\ mstream[c] => pc[c] \in {"stream", "drain"}
        /\ pc[c] \in {"stream", "drain"} /\ ~mstream[c] => mterm[c] \/ cancelled[c]

\* Check Init => IndInv at length 0, then IndInv /\ Next => IndInv'
\* at length 1 with IndInv as the initial predicate.
IndInv ==
    \* Give Apalache explicit domains for TypeOK's two subset constraints.
    /\ reserved \in SUBSET Keys
    /\ tickets \in SUBSET Keys
    /\ TypeOK
    /\ Ownership
    /\ Lifetime
    /\ Requests
    /\ NoUseAfterFree
    /\ AdmittedOnLiveHandle
    /\ StreamEndsWithTerminal
    /\ AcquireChecksReady
    /\ CacheHoldsAlive
    /\ RejectedRetained
    /\ CapRespected
    /\ TicketsReserved
    /\ CounterMatchesTickets
    /\ NoDuplicateKeyError
    /\ ShutdownReleasesAll
    /\ RestoreFindsSlotFree
=============================================================================
