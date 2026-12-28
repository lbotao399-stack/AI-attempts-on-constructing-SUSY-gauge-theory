# Canonical finite SU(2) adjoint-overlap regulator and original U1 input

Research-only exact source definitions for the declared equal-sided four-axis antiperiodic massless regulator. The actual compact SU(2) group, unique normalized Haar, literal smooth gauge collar, original Wilson matrix and sign series, full ordered Majorana Berezin source polynomial, raw physical microscopic rows, and original common vacuum denominator are defined in Lean. The fifth module binds these exact definitions to one canonical dependent finite-stage source input for the eventual U1 construction; it is not the final unconditional statement.

| Module | Audited theorems |
|---|---:|
| ActualSU2HaarU01 | 9 |
| ActualFiniteSU2OverlapU01 | 9 |
| ActualFiniteBerezinU01 | 5 |
| ActualMicroscopicRowsU01 | 10 |
| ActualU1FiniteInput | 6 |

No `sorry` or additional axioms. All 38 original printed theorems passed separate author and root direct Lean 4.19 `--trust=0` replay; the public packet explicitly audits the previously unprinted `unitary_closed` theorem as a 39th declaration. The verifier pins all five exact source blobs and the existing Mathlib dependencies; run from the checkout after the pinned donor Mathlib is built:

```sh
python3 -I -B -W error -u n1/research/mass_gap_u01_finite_input_20261228/verify.py
```

Expected final count: 39 trust-zero declarations, standard axioms only.

## Exact primary source bindings

The donor is `yang-mills-group/OpenAI-chiral-20261115` commit `986dd35e0c0c930b90b0cd5886fb066ff7126be0`. All six following blobs were independently retrieved from the immutable donor commit and hashed as Git objects:

| Donor source | Git blob | Literal definition |
|---|---|---|
| YM/CF/Lattice/Cliff.lean | aaea3fc5d8732937cb78b2bf3ab4575ca3fae30d | gamma, grading, spinJ |
| YM/CF/Operator/Gap.lean | db71bd3e8cf38dc64154e75552717e434acbc64d | lap, diff, H0, H |
| YM/CF/Operator/Series.lean | 1b15fc0b5224a50fdef22230ab250d9506651ff4 | polarity whole-space series |
| YM/CF/Operator/SignScalar.lean | c939cf5b9d2b49043580ca5c1c8d3baaaeb07f74 | binomial coefficients |
| YM/CF/Lattice/Overlap.lean | 87963f7dd352d0ef4ef29b075298251b2d95ad86 | half overlap |
| YM/CF/Lattice/Frame.lean | e422816d1e2a14c432510e05d4921517252b0fbc | spin seam, covariant transport |

Actual route sources below are under `n1/research/overlap_adjoint_20261205/`, verified at immutable main `099b60a8552f05b6741ddae4538ebc90348ce12e`:

| Source | Git blob | Binding |
|---|---|---|
| gauge_weight.md | b48862a87ad76d1e70707bb647f582671a73238f | unnormalized f*f collar and Wilson plaquette factor |
| measure_and_chiral.md | 1fd51842e3580d4434ec28a75565c891257b1d13 | one 12V Majorana field, ordering, positive exponent, C=-JΓ and massless overlap |
| overlap_occupied_words_dec24.md | 72170af7001bbbb355ebe1409d7f09eb4df5b1f1 | ordered source signs |
| overlap_charged_action_dec25.md | 6d9d9c3b0f2f35b0856586b211cf4c278dc2e548 | original same source denominator |
| overlap_joint_kernel_dec24.md | 50907fe5a28c16106122195226200267b9c534e8 | physical h=1 field and equation rows |
| ward20_current_and_defect.md | b329e53892664337843c780a5750c964309e57af | physical generators, four oriented clover, curvature-spin source |

The formal finite stage retains actual equal n even≥2, positive physical spacing, β≥0 and m=0, periodic gauge links and AP spin signs on all four axes. The older temporal-only sources are used only for the shared local convention, not cross-sector identities. No source-dependent vacuum refit, determinant square root or arbitrary Haar law appears.

## Scope and remaining U01 obligation

Independent narrow definition-scope acceptance is recorded in REVIEW.md. The literal sign series still needs exact admitted-support convergence and connection to the donor operator frame; the definition's use of `tsum` is not itself that analytic theorem. Measurability/integrability of allowed rows, nonzero denominator, positivity, all-rank sector/flag handling, and source-contact constraints remain separate. No selected RG trajectory or limit, continuum theory, H1 or final U1 is constructed by this packet. U01 remains 3/4 under the frozen diagnostic rubric until its actual admitted-support operator and source binding is complete. No score is changed.
