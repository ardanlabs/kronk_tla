---------------------------- MODULE ALifecycle ----------------------------
EXTENDS Lifecycle

\* One reservation belongs either to a load or to a published ticket.
\* While a handle is out of the cache, its callback owns that ticket up
\* to and including the step after the native free, before EvictRelease.
Ownership ==
    /\ Cardinality(reserved) <= Budget
    /\ \A k \in Keys :
         /\ (k \in reserved) <=> (lpc[k] = "load" \/ k \in tickets)
         /\ lpc[k] \in {"reserve", "evwait", "load"} => k \notin tickets
         /\ cache[k] # NoH => hkey[cache[k]] = k
         /\ LET callbacks == {h \in Handles : hkey[h] = k /\ evc[h] # "none"}
            IN Cardinality(callbacks) + (IF cache[k] = NoH THEN 0 ELSE 1)
               = (IF k \in tickets THEN 1 ELSE 0)
    /\ shut = (spc # "run")
    /\ spc \in {"items", "ok", "err"} => InFlight = {}

PoolOwns(h) == evc[h] # "none" \/ cache[hkey[h]] = h

\* Handle numbers are never reused. Failed validation may leave an
\* unowned marked handle, and failed unload may restore a marked one.
Lifetime ==
    \A h \in Handles :
        /\ (hst[h] # "none") <=> (h < nextH)
        /\ h < nextH => hkey[h] \in Keys
        /\ evc[h] \in {"queued", "unload"} => Alive(h)
        /\ evc[h] = "wait" => hst[h] = "live"
        /\ evc[h] = "model" => hst[h] = "marked"
        /\ evc[h] = "release" => hst[h] = "freed"
        /\ hst[h] = "live" => PoolOwns(h)

\* A cancelled caller can be idle before ModelFinish. Its native stream
\* still pins the handle and its reservation, but not the admission permit.
Requests ==
    \A c \in Clients :
        /\ pc[c] \in {"have", "wait", "run", "stream"} \/ mstream[c]
           => hh[c] \in Handles /\ hh[c] < nextH
        /\ NativeWork(c) => PoolOwns(hh[c]) /\ hkey[hh[c]] \in reserved
        /\ mstream[c] => pc[c] \in {"idle", "stream"}
        /\ pc[c] = "stream" /\ ~mstream[c] => mterm[c]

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
    /\ CacheHoldsAlive
    /\ TicketsReserved
    /\ CounterMatchesTickets
    /\ NoDuplicateKeyError
    /\ ShutdownReleasesAll
    /\ RestoreFindsSlotFree
=============================================================================
