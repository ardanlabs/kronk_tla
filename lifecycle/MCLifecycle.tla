---------------------------- MODULE MCLifecycle ----------------------------
(* Definitions that only the model checker needs. *)
EXTENDS Lifecycle, TLC

\* Keys and clients are interchangeable.  Safety runs only.
Symmetry == Permutations(Keys) \cup Permutations(Clients)
=============================================================================
