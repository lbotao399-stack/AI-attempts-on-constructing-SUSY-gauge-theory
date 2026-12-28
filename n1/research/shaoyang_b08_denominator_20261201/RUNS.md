# Execution and provenance receipt

Task execution date: 2026-11-30 UTC (branch/date suffix follows coordinator's suggested 20261201 workstream name). Computer: selected user Mac, CPU only. Isolated authorized clone `/tmp/shaoyang-susy-20261201-02`. No GPU, main merge, owner change, registry change or scoring edit.

## Read-only discovery

- `gh api repos/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commits/main --jq .sha`: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`, checked at start and before publication.
- `gh issue view 149 --comments`, `gh issue view 147 --comments`, `gh issue view 223 --comments` (explicit repository flag initially): read latest handoffs and independent #223 audit. Issue 223 is the PR discussion; its PR body/head were separately read.
- `gh issue view 149 --json assignees,title` and same for 147: both existing assignee `lbotao399-stack`; untouched.
- `gh pr list --state open --limit 60 --json number,title,headRefName`: existing related PRs identified in README. `gh pr view 223 --json headRefOid,body`: science pin `c9db87beb60f435f279905616445aeb4fd897132`.
- Read root and n1 AGENTS, COORDINATION, CONTRIBUTING, AGENT_BRIEFING, research INDEX, B08 catalog criterion, milestone workflow and relevant obstruction entries. The main ledger is a historical assessment; open PR claims were not relabeled as main acceptance.

## Isolation and derivation

- `gh repo clone lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory /tmp/shaoyang-susy-20261201-02`; `git switch -c shaoyang-susy-20261201-02` succeeded under the user's explicit independent-checkout instruction.
- `git fetch origin c9db87beb60f435f279905616445aeb4fd897132`; six `git show COMMIT:PATH` source reads stored byte-for-byte with Git/SHA256 hashes in sources.json.
- First calculation: expand correlated two-history coupling, retaining both covariance corrections and physical `(Zg/Z)^2`.
- Second independent method: exact shared-exterior and real-Hilbert Gram counterexamples; then analytic polynomial-root covering and inverse-moment integration. These are distinct methods, not independent human reviews.
- Failed inference routes and replacements are explicitly recorded in stress_tests.md. No interacting N=36 integral or tuned mass was computed.

## Validation

Actual command:

```
python3 -I -B n1/research/shaoyang_b08_denominator_20261201/verify.py
```

Author run and distinct reviewer replay: PASS, six source hashes and five primary finite groups. Repetition is not counted as additional science. Captured final replay: `verification.json`.

`python3 -I -B coordination/manage.py check` passed: 39 tasks, 21 PR snapshots, pinned assessment intact; no scientific proof certification.

`python3 -I -B docs/maintenance/research_index.py` regenerates the shared index. Initial placement under cliff40/15 caused the generator to replace that aggregate's title, so the packet was relocated to its own top-level `n1/research/shaoyang_b08_denominator_20261201/` entry. Source bytes were unchanged; command paths in authored notes/review were updated. Final `--check` and `git diff --check` passed. Shared registry and scoring files are byte-unchanged.

The independent AI reviewer requested explicit restriction of the mass interval to the physical Z>0 domain; it was incorporated and reread before approval at the bounded scope. See review.md. Neither reviewer nor author claims an actual denominator lower margin.

## Output binding and next step

The initial science commit is recorded in PUBLICATION.md in the subsequent receipt commit. The remote draft PR binds the final full commit; a commit cannot contain its own hash. Verify via `git rev-parse HEAD` and the remote PR `headRefOid`. No force push is used.

Remaining supplier: evaluate the actual corrected retained determinant, at a mass in the numerator's identical admissible geometry/domain, with lower bound exceeding the normalized error. Alternatively certify actual polynomial coefficients and zero exclusion with cutoff-uniform control. The present mass-average conditional estimate is not such a supplier and cannot choose a tuned mass.
