--------------------------- MODULE MCMediaPrepare ---------------------------
(* Definitions that only the model checker needs. *)
EXTENDS MediaPrepare, TLC

\* Jobs are interchangeable.  Safety runs only.
Symmetry == Permutations(Jobs)
=============================================================================
