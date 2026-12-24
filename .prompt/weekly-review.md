# Weekly Kronk model review

Bring the existing TLA+ models up to date with Kronk `main`. Make local changes in `kronk_tla` only. Leave the working files and branch in `../kronk` alone. Ask before pushing or filing issues.

1. Fetch `main` from `ardanlabs/kronk` and pin its full commit ID for this review. Use `git show`, `git diff` or a disposable checkout at that commit, even if the sibling checkout is on another branch. Start at `kronk.reviewed`, not a calendar date or the last push. If the two commits match, report that the review is current.
2. Run `./drift.sh ../kronk <pinned-sha>`. Exit 1 lists work to review. A comparison error blocks the review. Also scan the full range for renamed files, new helpers, dependencies and changes to Chapter 20 of the Kronk manual that `kronk.paths` could miss. Update the path map where modeled behavior moved.
3. Compare each affected model's actions and assumptions with the Go code, including cancellation, errors and cleanup. Explain which changes leave the model accurate. Where behavior changed, update the actions, proofs and documentation. Preserve the contract and rerun the same rule against a fix. Follow the README for promoting a historical rule that now holds.
4. Run `./check.sh <directory>` and `./apalache.sh <directory>` for every affected directory, plus `./check.sh --known <directory>` wherever a `*Known.cfg` exists. Run the full suites for shared runner changes. Investigate unexpected results using “Reading a failure” in the README. Keep new violations visible in ordinary checks.
5. Only after the full range is reviewed and the checks are accounted for, put the pinned SHA in `kronk.reviewed` and rerun drift against that SHA. Leave the marker unchanged if review or verification is incomplete. Report any newer commits separately so they stay in next week's review.

Summarize the reviewed range, affected models, verification results and unresolved findings. Recommend one concrete gap to investigate next with `.prompt/find-bugs.md`.
