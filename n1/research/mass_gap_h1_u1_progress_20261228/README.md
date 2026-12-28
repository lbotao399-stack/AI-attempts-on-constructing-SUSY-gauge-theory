# Independent Xu-gap H1 and U1 proof-progress scorecards

The official [Xu rubric 2.0](../mass_gap_formal_20261227/COMPLETION.md) remains unchanged. That rubric deliberately awards zero points to H1 and reserves the last eight for an unconditional U1 proof. It therefore does not distinguish major intermediate progress after 92.

This directory supplies two separate 100-point dependency ledgers for the same task. H1 grades the conditional continuum theorem's composition; U1 grades actual lattice-to-continuum physical input discharge and its unconditional application. No averaging or addition to the official Xu score. In H1 a completed connector may use precisely named upstream hypotheses without an additional unproved intermediate premise, while U1 credits a complete atom only for the actual physical/formal supplier. The score does not estimate remaining time, probability, or amount of mathematical work.

- [Current generated scores and atomic residuals](SCORE.md)
- [Frozen criteria, weights and dependency edges](rubric.json)
- [Initial evidence decisions](initial.json) and [future review transitions](revisions.json)
- `python3 -I -B -W error verify.py --check` verifies source identity, arithmetic, dependency DAG, terminal locks and generated documents; `verify.py` renders. It does not certify the underlying mathematics. `python3 -I -B test_progress.py` checks transition and terminal rejection cases.

The final H1 and U1 grades cannot reach 100 unless the corresponding original formal proof gate is accepted in the official evidence registry. No official grading criteria are modified here.

For later transitions, `review.receipt` is a Git-pinned evidence record (`path`, `commit`, `blob_sha`) of the distinct reviewer’s actual scope decision. The verifier authenticates the receipt bytes and enforces a different declared implementation author/reviewer; scientific independence and validity still require human or distinct-model review.

The original official scorer is independently authoritative: presence of its evidence/target record is a necessary terminal guard here, not a substitute for the official trust-zero replay, exact source pins and reviewed acceptance. Historical Git objects are required for exact commit-to-path evidence validation even if worktree bytes match.
