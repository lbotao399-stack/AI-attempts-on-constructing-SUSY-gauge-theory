# Scope of the reduction

This is a step in [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) and
[#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686) toward the original SU(2) construction.
The main revision at the start was [`4087a3d74`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/4087a3d745e00a844a75d6b0f1442a2eb4d9ad09).
The work builds on the [translation and time-form proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7a036a5481beaa2db2dd07c7e01931efbf548f18/n1/research/mass_gap_u05_time_forms_20261231/README.md).
The [input manifest and replay](replay.md) use the precise revisions
of the Lean definitions, including an explicit adaptation in an
upstream scalar bound.

## What is kept fixed

Use the trajectory, periodic gauge links, four antiperiodic spin
directions, Majorana normalizations and point-splitting conventions
of the [lattice statement](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_statement_20261229/LatticeGap/Limit.lean).
The period index is $i$, the cutoff index $N$. In the notation of
the proof, $D$ is the [prescription at zero mass](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/Bounds.lean#L696-L702).
$R$ is the renormalization for the trajectory under consideration.
$R$ and $D.R$ need not be the same map. The two have different
centers and can have different masses.

[`BoundsSplit.Leaves R z D`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/Bounds.lean#L1403-L1409)
includes the grid, conventions, grid translations, finite reflection
estimate, filled cells and mass comparison. The last comparison
controls **all** unit words in the fixed ball, at the selected
interior distance, for each specified finite alphabet and word
length. The proof uses the supplied estimate. Bounds for one fixed
word cannot establish this premise.

## What the proof changes

* [`ordinary_reflection`](Facts.lean) starts at these ordinary
  bounds and a fixed selection. It needs the literal reflection
  action, the weak interior bounds in [Interior.lean](Interior.lean),
  the point and rotation clauses and agreement of the adjoint
  modulo the null labels.
* [`facts`](Facts.lean) uses the quantitative
  [many-field bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/Chessboard.lean#L28-L32)
  as well. In addition to the indicated adjoint, rotation and point
  data it needs scalar translation and the derivative clause. The
  many-field bound supplies the interior estimates and enters the
  independent [operator proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4087a3d745e00a844a75d6b0f1442a2eb4d9ad09/n1/research/mass_gap_u05_anisotropic_chessboard_20261230/Operator.lean).
* [`assemble`](Assembly.lean) starts one step earlier. It derives
  the ordinary estimates from [four ordered ones](Four.lean)
  and the [two contact conditions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/Root.lean#L44-L46).
  It also gives `FixedPeriodBound`, `LimitBound` and existence
  of a selection. [`original_facts`](Ordered.lean) is the version
  with the energy and flux conditions of the sector proofs.

There is no use here of a comparison of the full vacuum density
to the massless density by a polynomial factor. There is still a
mass comparison for the correlations. The separate
[positive-mass route](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/73ba7284cbb80b0428348da9557c168db78d3c1d/n1/research/mass_gap_u05_massive_reflection_20261231/README.md) uses other hypotheses.

## Remaining physics

The next task for reflection is a proof of
[`ReflectionPositiveO`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/Bridge.lean#L93-L101)
with the required period and cutoff quantifiers, together with the
many-field and filled estimates. The small terms from the reflection
boundaries must be controlled with the original normalization.
A positive cone after a change of center alone cannot do this.

This argument does not prove the needed choices of fields,
interacting uniform estimates, contacts, vacuum energy identities,
smooth point kernels, free scaling limits, construction of the
physical sector or a positive mass gap. The field laws proved
here are conditional on the stated inputs. Independent review
should check the finite-alphabet quantifier, the two uses of
centering, and the limit at the moving seam.
