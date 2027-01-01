# Scope and source record

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [task #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
`overlap-adjoint-20261205`, XuGap H1, U1.U05.
Human operator Li Botao. AI author OpenAI Codex GPT-6 `/root`.
Work started 31 December 2026 at 01:45 UTC, from
[main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/d81a0e4e8e5e223a2bf13085cf776f055f2f15a0) with the [extensive-order proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/016090ead75a00c3fbc410e7eb974e70e36915c7/n1/research/mass_gap_u05_extensive_orders_20261231/README.md).
Destination `n1/research/mass_gap_u05_massive_reflection_20261231`.
The signed discussion and pull request identify the proof commit.

## Question

Can the positive residual mass itself supply the denominator for
the heat argument, and can the original ordinary and ordered
selections be compared without first changing the sea mass?
Keep the interacting link law, the bare coupling, all four spin
seams, Majorana orientation, vacuum normalization, support
conditions and order of limits. Track the comparison to zero as a
separate implication.

The [lattice definitions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/Bounds.lean) and
[ordered comparisons](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/Bridge.lean) determine
the fixed-period and infinite-volume targets. The old
[paired construction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cf6efd992e2359cfacaa5e1f30ec09fb3e99fea3/n1/research/mass_gap_u05_paired_words_20261230/README.md) provides the reflected
finite positive form and the half-lattice argument.
[Heat comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/71a41639990b9144dbbb217b5c75eb1747f2412e/n1/research/mass_gap_u05_heat_identity_20261230/README.md) and
[boundary words](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43d77c8743a1804e301d71508d446c9e277b797c/n1/research/mass_gap_u05_boundary_words_20261230/README.md) supply the trace split,
chiral majorant and log-time estimates. The
[zero-free disk](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/307b7e31a01fbea4962fdf8c4efca77d28a284b4/n1/research/mass_gap_u05_vacuum_disk_20261230/README.md) and
[volume bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/016090ead75a00c3fbc410e7eb974e70e36915c7/n1/research/mass_gap_u05_extensive_orders_20261231/README.md) isolate the earlier test at
zero. The present proof uses the strict two-mass lower bound from
that analysis. The logarithmic approximation at positive mass
only needs its own vacuum.

## What remains open

The signed connected response is needed **at the actual mass**
and for the actual packet. The polynomial floor alone does not
bound that response. Compactness also needs control of products
occupying all cells at once. Matching ordinary operators requires
a statement about contacts at the prescribed renormalization.
Even the existence of a nontrivial limiting observable is a
separate test. These conditions are explicit in the
[statements](Statements.lean) and [conclusion](Result.lean).

The schedule example changes only the mass in a given trajectory.
It supplies neither a choice of interacting renormalization nor
all data of a physical programme. In particular, no theorem
identifies a finite positive-mass expectation with its value at
zero. The remaining sparse-order problem in the direct zero-mass
method is unaffected.
