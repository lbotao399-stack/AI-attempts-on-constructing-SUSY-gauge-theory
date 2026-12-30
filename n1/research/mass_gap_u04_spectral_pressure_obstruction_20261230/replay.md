# Replaying the spectral-pressure calculation

Run in this directory in a full checkout with the
[input revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/b3c00a3b9b59297afdf0e27f9d092e8d37af45f5)
available in Git, Lean 4.19.0 at `6caaee842e94` and the pinned
[Lake dependencies](../mass_gap_formal_20261227/lake-manifest.json)
built in the adjacent XuGap project.

```sh
python3 -I -B -W error -u check_exact.py
python3 -I -B -W error -u check_native.py
python3 -I -B -W error -u verify.py --sources-only
python3 -I -B -W error -u verify.py --jobs 2 --out /workspace/scratch/wp-formal-2
```

Use a fresh output directory or omit `--out` for a temporary
one. Only the second command uses NumPy, here version 2.3.5.
The [verifier](verify.py) uses Git identities of the cited
sources, checks inherited catalogs and the exact import
closure, and records a manifest of inputs, module bytes,
imports and public queries. It verifies dependency revisions
and builds in the new root with `-j1 --trust=0` for each
module. It does not change the graded project.

## Lean coverage

The 120 inherited modules and 726 reports are from the
[original ordered integral](../mass_gap_u04_actual_ward_gram_20261230/verify.py)
and [moving observer](../overlap_adjoint_20261205/MovingObserver/verify.py)
closures. Shared modules must agree byte for byte. The
30 local modules add 106 theorems and 132 reports including
definitions. The [public entry](Conclusion.lean) imports
the complete 150-module closure. All 858 reports are checked
again together. The clean combined run passed and a separate source and declaration audit matched all individual and joint reports. The allowlist is `propext`, `Quot.sound`
and `Classical.choice`. The inherited
`XuGap.ActualU2GWAlgebra` has one specific permitted tactic
suggestion, only at the beginning of that module's log.

| SHA-256 input | Digest |
| --- | --- |
| 312 cited paths and Git IDs | `a0270edf2e77ee1b3e407f0d9c5cdcbd6f962c16da9e856692a748cbca91796d` |
| Inherited module sources | `5b74a4915bc713975c9935a20c5b8707ed757a45bbfee5a457cf2e419217e666` |
| Full manifest | `da440c65ec6f366831991cf1c0fb3c6c6f7941845bc96e2481d4945533a442c3` |
| Sorted public reports | `e439bf26f38d5f2768db0c0c31ac9b6b37de2a9cbe9686953c41f73499c5ab63` |

The relevant theorem groups are as follows.

| Files | Conclusion and hypotheses |
| --- | --- |
| [Pressure](Pressure.lean), [Aperture](Aperture.lean) | Identify the ordered lift on admitted links. A native rank event with given mass forces the integrated ratio. |
| [Count](Count.lean), [Tilt](Tilt.lean), [Test](Test.lean) | Logarithmic comparison and a tilted count under a lower bound on the ratio to a positive reference. |
| [Tiny](Tiny.lean), [Vacuum](Vacuum.lean), [Quota](Quota.lean) | Tiny mass comparison and passage to zero on an unchanged measurable event, at fixed cutoff. |
| [Sequence](Sequence.lean) | A sequence of such rank events excludes uniform profiles and the column supplier with the stated volume hypothesis. |
| [SmallRow](SmallRow.lean), [Capture](Capture.lean), [Gain](Gain.lean) | A strict candidate, continuous finite searches, dominated convergence and one integrated lower bound. |
| [Readout](Readout.lean), [Normalize](Normalize.lean), [Conclusion](Conclusion.lean) | The actual contact, physical units, original complex denominator and two-row lower bound, including the sequence implication. |

The rank **probabilities**, estimates of the small comparison
vacuum on the physical sequence, fixed-degree optimum and
gauge-covariant refinement are written arguments. The
finite witness in Lean has exactly the all-link quantifier
of #1787 and assumes the event supplied in
[Growth](growth.md). No formal end-to-end construction of
that interacting hierarchy is claimed.

## Other checks and sensitivity

[Exact arithmetic](check_exact.py) passed 12,892 checks in
36 groups. They include 12,880 arithmetic tests, one wrapped
report and rejection of 11 altered reports. Direct ordered
exterior products in Gaussian rationals test the contact,
reversal sign, unitary skew blocks, equal heights, repeated
rows, singular saturation, phase, hard maximum and gauge
rotation. All degrees through eight test restricted coefficients, zero-slot counts and the transition to the full product. Rational root and logarithm enclosures test the
integrated tilted inequality in 96 mixtures or reference
choices. Root bounds are checked by integer powers.
Tiny logarithms use alternating bounds without an absolute
rounding floor. A fixed search depth in an early test was
too small for a late successful row with tiny margin.
The final stabilization check uses its index plus the
ceiling of the reciprocal margin, including the no-hit case.

[Native numerical checks](check_native.py) passed 2,072 tests
on five side-two four-AP systems of matrix dimension 192.
The [pinned link builder](../mass_gap_u12_link_differentiation_20261229/check_links.py)
is checked by SHA-256. There are two flat torons with
eight-dimensional null spaces, the free system and two
perturbed systems in the strict collar, with four masses
and six even row counts. One early SVD test normalized
a nearly dependent projected vector. The final test chooses
the largest residual in the next prefix and forms the
**skew** partner, with a separate null-space branch.
It checks the bordered log determinant at the optimum,
gauge images, the covariant tree frame on its live branch,
contact sign and the shifted trace inequality.
Worst discrepancy relative to the larger of one and the
reference magnitude was $6.15\times 10^{-11}$ here.
These are finite falsification checks. No probability or
continuum assertion is inferred from the samples.
