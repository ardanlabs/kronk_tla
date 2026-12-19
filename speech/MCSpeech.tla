------------------------------ MODULE MCSpeech ------------------------------
(* Definitions that only the model checker needs. *)
EXTENDS Speech, TLC

\* Callers are interchangeable.  Safety runs only.
Symmetry == Permutations(Callers)
=============================================================================
