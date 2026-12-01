# Pure YM stopping handoff: two unprinted endpoint axiom reports

This is an evidence map, not a new execution or acceptance claim. The archived [original](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/evidence/historical/submission-comparator/ym-comparator.log) and [combined](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/evidence/historical/acceptance-comparator/acceptance-comparator.log) Comparator skims have matching theorem/export identities but no dedicated axiom diagnostic for their exact theorem. The missing line is **not** a claim of zero axioms, a kernel failure, or missing source; keep these facts distinct. The OPE historical skim does contain that exact diagnostic, but it is not the current run.

## Minimum evidence, without starting anything now

| Endpoint | Immutable package paths (at committee `b379615f559643d30b49fb2e05e1efb83d755fc8`) | Exact outstanding observation |
|---|---|---|
| Original `YangMills.jointExistence` | [config](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/verification/submission.json), `submission/Challenge.lean`, `submission/Solution.lean`, `submission/lean-toolchain`, `submission/lake-manifest.json` | The official review's 13-name schedule does not contain this original name. The current run's `comparator-submission.log` may have an explicit `'YangMills.jointExistence' depends on axioms: [...]` or the exact axiom-free form. If neither exists, record **not printed**; a separate exact-name Lean audit plus its source/CWD/toolchain/log hashes would be needed for that additional claim. |
| Combined `YMReview.Acceptance.combined_acceptance` | [config](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/verification/acceptance.json), `verification/AcceptanceChallenge.lean`, `checks/CombinedAcceptance.lean`, `checks/AxiomAudit.lean` and exact imported review source | This name **is** in the pinned runner's expected 13 audit names. Read the already-existing `review-*.log` files for the exact diagnostic, and require the same-run `result.json.review.declarations` entry to match. The official rule is exactly one occurrence of this name across all review module logs; require the actual producing log and its hash, not a guessed module filename. It need not be repeated in `comparator-acceptance.log`. |

Read existing artifacts only if the pre-existing owner run directory and independent digest inventory become available. For a portable archive that contains those files, the exact discovery probes are read-only:

```sh
grep -nF "'YangMills.jointExistence'" "$OWNER_RUN/comparator-submission.log"
grep -nF "'YMReview.Acceptance.combined_acceptance'" "$OWNER_RUN"/review-*.log
```

Anchor subsequent interpretation to dedicated `depends on axioms: [...]` or the exact `does not depend on any axioms` form, not bare grep hits. For the combined stage the official parser specifically expects a `depends on axioms` record as defined by [verify.py:118–134](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/scripts/verify.py#L118-L134). In the event a separate original audit is later authorized, the minimal source would be `import Solution` plus `#print axioms YangMills.jointExistence`, run with the existing submission build and its Lean 4.32.0 CWD using `lake env lean /absolute/immutable/AxiomProbe.lean`. That command has **not** been run. A standalone added audit can clarify the original axiom dependency but cannot replace official Comparator, control, full build, or closing-integrity stages.

For either claim keep the immutable package SHA and input manifest hashes, exact source/module and theorem, actual command argv and CWD, original Lean version/dependency revisions, exit code, raw stdout/stderr SHA-256 and independently delivered owner inventory binding. Never infer dependent axioms from the requested export roots, which include the configured permission allowlist regardless of theorem use.

At the stopping point, #113's stored 17:16:45 UTC snapshot still provides 2,943-module historical progress only; no new original/combined report or live execution was observed. No owner contact or build was attempted.
