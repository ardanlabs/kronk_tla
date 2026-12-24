---------------------------- MODULE MCBatchEngine ----------------------------
(* Definitions that only the model checker needs. *)
EXTENDS BatchEngine, TLC

\* Every consumer keeps the rule of 20.5.3.
NoJobs == {}

\* Jobs and slots are interchangeable.  Safety runs only.
Symmetry == Permutations(Jobs) \cup Permutations(Slots)
=============================================================================
