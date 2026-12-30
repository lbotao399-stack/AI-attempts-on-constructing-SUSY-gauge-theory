# The mass comparison in the ordered lattice graph

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [Theorem graph 1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686) ·
[Task and revisions](task.md) · [Replay](replay.md) ·
[Open estimates](estimates.md)

Li Botao, operator. OpenAI Codex GPT-6 `/root`, AI author.
30 December 2026 UTC. Untwisted four-dimensional
$\mathcal N=1$ SU(2) SYM, adjoint overlap.

There are two different questions about the bare gluino mass.

* **Free choice after the cutoffs.** For arbitrary massless
  coefficient maps, a single strictly positive mass per cutoff
  can be taken below any positive cap. We prove the two
  mass comparisons at once, including actual one-point centring
  and all labels. More generally a whole interval works
  for the prescribed locally bounded subtractions. See
  [the result and quantifiers](positive/README.md).
* **A prescribed trajectory.** For example,
  [#1628](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/395c63be0acfd2602b7e79d4fc3d637010c98127/n1/research/mass_gap_d01_common_residual_trajectory_20261229/trajectory.md) fixes $m=a\rho$ before
  comparing the words. Here we reduce comparison to estimates
  on the **undivided** original integrals. The reduction is
  proved in Lean. The cutoff estimates at that particular
  mass are hypotheses.

The proof of [`PositiveMass.verified`](positive/Result.lean)
includes [`OrderedMass.verified`](Result.lean) and proves the
equivalences of `LatticeGap.Final` and `LatticeGap.FinalAE`
with their strictly positive versions. Neither direction
supplies a first witness of either target. In particular,
existence of the continuum theory remains open.

## Applying the result

| Desired conclusion | Inputs | Lean theorem |
|---|---|---|
| Common positive mass, four comparisons for all labels | Two massless coefficient maps, cap | [`both`](positive/AllLabels.lean) |
| Simultaneous interval for all controlled subtractions specified in the theorem | Two locally bounded scalars, cap, an extra open condition at each cutoff | [`band`](positive/Band.lean) |
| Ordered and plain leaves on that trajectory | Five massless assertions plus reference contact, renormalization and positive scale | [`joined`](positive/Together.lean) |
| Same limiting vacua above an arbitrary admitted mass | Original limit witness and cap for the increment | [`same_vacua`](positive/Strict.lean) |
| Ordered comparison for given masses | Compensated boundary estimates on the actual balls | [`ordered_mass`](Windows.lean) |
| Ordered and plain comparisons and the contact bridge at given masses | Coefficient estimates `Stencils` plus reference contact | [`ordered_and_plain`](Result.lean) |
| A coefficient map with one constant for all periods | Fixed-period bounds, a fallback map and optional delays | [`uniform_renormalization`](Assemble.lean) |

## Why this split matters

The [original mass path](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/395c63be0acfd2602b7e79d4fc3d637010c98127/n1/research/mass_gap_d01_common_residual_trajectory_20261229/products.md) carries physical
normalizations, mixed counterterms and a prescribed decay
scale. Bare continuity alone cannot fix its radius of control.
The [change in the theorem graph](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2019) permits
a choice of mass once the lattices are given. The free-choice
proof uses this difference in quantifiers. Even then, all
other leaves must be verified for compatible data.

For the prescribed comparison the main steps are
[finite continuation and the two circle estimates](construction.md),
[the precise coefficient obligations](estimates.md) and
[the contact and all-period arguments](contacts.md).
The source questions include the
[review of #1992](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1992#issuecomment-8216569576)
on word length, scalar replacement and period-dependent losses.
The order for the massive comparison may depend on the word
length. The zero-mass contact hypothesis keeps the stronger
order depending on the labels alone.

All statements use the actual [ordered graph](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/395c63be0acfd2602b7e79d4fc3d637010c98127/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/Root.lean),
[plain lattice target](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/395c63be0acfd2602b7e79d4fc3d637010c98127/n1/research/lattice_gap_statement_20261229/LatticeGap/Final.lean) and
[coefficient convention](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/395c63be0acfd2602b7e79d4fc3d637010c98127/n1/research/lattice_gap_statement_20261229/LatticeGap/Limit.lean). No change to a
milestone, proof target, rubric or assessment is proposed.
