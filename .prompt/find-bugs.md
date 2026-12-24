# Find a new Kronk bug

Investigate one concurrency or resource-lifetime risk in Kronk using TLA+. Use the subsystem I name, or choose the most consequential untested interaction from the weekly review, recent fixes and model exclusions. Check the README findings, historical traces and existing Kronk issues for duplicates.

Work against the exact Kronk commit in `kronk.reviewed`. Fetch `main` and compare it with that commit first. If newer changes affect the scenario, run `.prompt/weekly-review.md` before relying on the model. Use a disposable checkout for Go experiments. Keep lasting changes in `kronk_tla` and ask before pushing, filing an issue or changing Kronk itself.

1. State the user-visible failure and the rule that should prevent it. Cite the contract and the Go functions involved. Identify the specific interleaving or failure path the current model misses, such as cancellation between two writes that must agree.
2. Extend the closest model or add a focused scenario following “Adding a spec” in the README. Split steps only where another participant can observe or interrupt them. Pick small bounds that distinguish the participants and exercise the risk. Register the check in the ordinary suite, even if it fails.
3. Run the affected TLC and Apalache checks and any historical traces for that directory. In a scratch copy, show that the same rule distinguishes correct behavior from a deliberate fault. If the real model fails, try the proposed correction in the scratch copy instead. Keep the checked-in model faithful to the actual code.
4. Reduce a failing trace to the shortest schedule you can reproduce. Check that each step is reachable in Go, including locks and cancellation points. Reproduce it at the pinned commit with a focused test or controlled experiment and compare against a control. Distinguish a bad model or an incomplete proof from a real defect.

Report the commit, scenario, bounds, rule and commands. For a confirmed defect, draft a Kronk issue with the impact, numbered schedule, expected and observed results, and reproduction instructions. Otherwise say what the checks ruled out, what remains unverified and which case to try next.
