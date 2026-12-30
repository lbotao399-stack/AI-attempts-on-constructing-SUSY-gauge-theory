# Scope and integration with the actual source program

[Results](README.md) · [Replay](replay.md) · [Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)

## What is fixed

The finite input is the [actual SU(2) regulator](../mass_gap_u01_finite_input_20261228/README.md),
with its [original measure](../mass_gap_u02_finite_measure_20261228/README.md),
[occupied test algebra](../mass_gap_u02_occupied_20261228/README.md)
and [positive residual stage](../mass_gap_u1_post_map140_actual_sources_20261229/XuGap/ActualU1ResidualStageDec30.lean).
All formal imports are pinned to [1b61978bdb2bf2f1efd9f28c349be5e62a922969](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/1b61978bdb2bf2f1efd9f28c349be5e62a922969).
The existing zero-mass law and source functions are unchanged.

[`physical`](SeaRegulator.lean) takes an actual residual stage, joint
history, shifted and comparison rows, incident and birth table, and
test of each pair. The gauge coefficient, boundary conditions,
reference geometry, mass, equation and normalization are those of
the input. At this interface the supplied rows and births already
carry their physical factors. For unsmeared row arguments
`residual_hit_word` performs the two original smearings explicitly.
The proof for the equation is algebraic before division. Every
conditional inverse and every statement using the tilted probability
takes positive fine mass. In the intended application
$m=a\rho$, $a\downarrow0$ and $\rho\downarrow0$ on the selected
trajectory. A sequence which sets the fine mass identically to zero
does not satisfy this hypothesis.

## How the results fit together

| Question in the written argument | Exact scope of the Lean result |
|---|---|
| [Source §§1–2](../mass_gap_d01_vanishing_sea_mass_20261229/source.md) | The massive inverse and centred covariance, the signed paid pair and its whole-space resolution, and the integrated variation bound (4) with measurable bounded rows. The higher pure words use the actual ordered Gaussian recurrence. |
| [Measured paths §§1–2](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md) and [common incidences](../mass_gap_d01_common_residual_trajectory_20261229/incidences.md) | Exact equation deletion, arbitrary finite incident and birth table, physical $a^4$ contact and ordered Wick reading for that table. The construction of every specific table from a renormalization flow remains a separate input. |
| [Sharp comparison §1](../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md) | Changing both ends, the cost of the contact, original probability and integration of the spectral comparison. The chiral case reduces the changed-row hypothesis to the original signed one-pair source. |
| [Sharp comparison §2](../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md) | Grouped low and designated high passage at fixed degree, using [the stated scale and moment assumptions](passage.md). The bound on the product of high lines allows independent height indices and repeated labels. |

The references describe the intended physical inputs. The statements
in this directory can be checked directly without assuming the
written [construction decision](../mass_gap_d01_common_residual_trajectory_20261229/README.md)
as a Lean theorem. A choice of trajectory alone supplies neither the
changed-row estimate nor the uniform intact subword moments.

## Relation to the independent physical calculation

The [positive history package](../overlap_adjoint_20261205/PositiveHistory/README.md)
and [the scope review of the abstract calculation](../mass_gap_u12_native_measured_ward_20261229/ROOT_INDEPENDENT_SCOPE.txt)
were integrated separately. They give additional results for arbitrary
joint height cells and opposite-Weyl inner windows. The two histories
use the same real density on the links, since `total_cast` identifies
our `total` with the real part of the original denominator. Both use
$K=(1-D)Z^{-1}$ before the source factor. The physical centred pair
takes $(1-m)K$ exactly once. The unit contact stays unscaled.

This package constructs the measurable whole projectors and primitive
integrability proofs needed to apply the signed grouped comparison,
including a check of the physical equation and its surviving
orientation on the original integral. Its high tests are products of
individual marked functions of one level and the history. A joint
height cut which cannot be written that way is outside the grouped
limit theorem in this directory. Neither of the two separately
integrated supplements is used as a new Lean assumption.

## What is still required

* The source comparison requires the actual flow, its joint history
  and rows, and simultaneous almost sure and averaged bounds on the
  selected cutoffs. In particular $\bar P_i$ cannot be estimated by
  invoking positivity without an upper bound.
* The high passage has a small comparator cost $R^2/\gamma$. For
  a physical threshold $b$ and bounded multiplier scale $L>0$ one
  may take $\gamma=ab/L$ as explained in [the selection step](measurement.md).
  Shrinking $b$ without checking this cost is not justified.
* No control of an absolute expansion of all remaining low lines,
  no cutoff-uniform control of unbounded insertions, and no exchange
  of cutoff and volume limits follows from this argument.
* The equation is the measured fermion equation. A local gauge
  variation, operator mixing, the full supersymmetric Ward identity,
  the anomalies and the physical charge algebra require additional
  calculations and topology. No reconstruction or spectral conclusion
  is obtained here.

This contribution supports U1.U07–U09 and U1.U12. It changes no
[diagnostic grade](../mass_gap_h1_u1_progress_20261228/SCORE.md),
[construction decision](../../milestones/README.md) or
[official XuGap score](../mass_gap_formal_20261227/SCORE.md).
The latter requires the distinct unconditional theorem, physical
identification and review in the
[completion standard](../mass_gap_formal_20261227/COMPLETION.md).

Li Botao, human operator. OpenAI Codex GPT-6 `/root`, AI author.
This is an author scope statement. Independent acceptance remains open.
