# Task and scope

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), [XuGap H1, U1.U05](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686),
regulator `overlap-adjoint-20261205`. Li Botao, operator.
OpenAI Codex GPT-6 `/root`, AI author. Started 30 December 2026 UTC.
Output `n1/research/mass_gap_u05_boundary_words_20261230`.

The initial [main tree](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/5eb3ab434002cf895526036f47ffc9215a9e971c)
and the exact [heat identity commit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/71a41639990b9144dbbb217b5c75eb1747f2412e)
in [PR #2185](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2185) specify the task. The
[loader](inputs.py) pins the latter's **directory** by Git tree
`39b8562e7aaa14ac21052aa72b9b11e294335342`. The preceding inputs
are pinned separately. The [replay](replay.md) lists digests.
The PR and signed research record identify the output commit.

## First missing estimate

The [heat comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/71a41639990b9144dbbb217b5c75eb1747f2412e/n1/research/mass_gap_u05_heat_identity_20261230/comparison.md) needs a signed response for
a change in the gauge weight of an ordered product. The leading
action is extensive. The first task was to remove the interior
terms while retaining positive semidefiniteness, then give a bound
uniform in the truncation depth for the remaining part. The
[interface proof](interface.md) does both. The
[ordered reflection condition](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/Bridge.lean#L93-L98)
also requires the original plane, with the constants and fields
of the **same** notes and trajectory.

The [joint result](Result.lean) keeps the real physical coupling
fixed in the comparison. It includes a half-step estimate,
positive mass criteria and a conditional application. There is
no restriction to smooth fields, a nonsingular topology sector
or a bosonic source family.

## Scope of the implication

The input [notes and conventions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/lattice_gap_dag_20261229/LatticeDag/Bounds.lean) specify
the renormalization $R$ at zero mass, generating labels $G$,
the reflection $\theta$ and the scalar subtraction. We assume
covariance of $R$ and $\theta_\mu V=\mathrm{lrefl}_{\mu-1} V$
with the file's cyclic axes. We prove the conclusion for the
notes with scalar replaced by [the exact ordered mean](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/Mean.lean#L93-L98).
One cannot infer that any preassigned scalar has this value.
The proof also supplies tests for more general [coefficient data](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/mass_gap_u05_paired_words_20261230/PhysicalHeat.lean)
in [`CellTest`](SignedCells.lean) and [`SurfaceTest`](Upper.lean).

For each fixed period the cutoff tends to infinity first.
A [strict word](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/mass_gap_u05_paired_words_20261230/Strict.lean) has labels in $G$, support
inside the period box and at positive distance from the plane,
and pairwise separated marks. The separation parameter is fixed
before the cutoff. All finite families and complex directions
in their quadratic forms are quantified. The conclusion is
eventual proximity to the nonnegative real axis in every such
direction. It does not give an exact finite-cutoff inequality
for the sharp action.

## Failed shortcuts and remaining work

* Bounding a change of gauge weight by its supremum would cost
  an exponential of the volume. Even the [area bound](Surface.lean)
  can grow too quickly in an exponential. The proof instead
  factors the interior exactly and computes the signed response
  of the remainder.
* Dividing each correlation by the massless Pfaffian would drop
  insertions on its zero set. The [change of frame](relative.md)
  uses an auxiliary *massive* Pfaffian and leaves the original
  massless integral intact.
* Moving the plane with one derivative can lose more powers of
  the cutoff than it gains. Exact lattice translations let
  [arbitrarily high differences](powers.md) use the same power
  bound for the field.
* A mass estimate at a freely chosen sequence converging to zero
  would miss the inverse-power scale. See [the one-site test](chiral.md).
  The first remaining vacuum question is control of the
  low eigenvalues under their own massive measure. The second
  question is a lower bound on the [interface response](boundary.md)
  with the actual ordered sources. The numerical checks do not
  settle either question or the other independent leaves of U1.
