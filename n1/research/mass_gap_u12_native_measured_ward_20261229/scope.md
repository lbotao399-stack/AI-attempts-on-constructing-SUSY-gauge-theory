# Scope of the formal deductions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [Results](README.md) · [Fixed inputs](sources.sha256)

The adjoint overlap application uses four equal sides, periodic gauge
links, four antiperiodic spin transitions, the smooth positive collar,
one original Majorana orientation and one vacuum division at zero
angle and trivial imposed center. The construction argument uses
a positive mass at each finite cutoff, vanishing in physical units,
with the original gauge coefficient on the calibrated residual path.
The finite mass enters the vacuum as well as each source occurrence.
The [common trajectory](../mass_gap_d01_common_residual_trajectory_20261229/README.md)
uses the indicated written hypotheses including the cited November
work. This packet does not translate those hypotheses into new Lean
axioms or into statements about a massless inverse.

## Matching the inputs

| Formal result | Input still needed in the adjoint application |
|---|---|
| `Frame.observe_ward` and `Frame.observe_commutators` | The true left deletion law, the same charge convention, closure on the measured multipliers and every external normalization of the [physical equations](../overlap_adjoint_20261205/MeasuredEquations/equations.md). |
| `full_gauge_action`, `Frame.varying_packet` and `PairLaw.derivative` | Physical row and matrix derivatives, actual Gaussian recurrence, trace and centered change of variables, exchange of the weighted derivative with link integration, all [marked jet](../overlap_adjoint_20261205/MeasuredEquations/jets.md) estimates and physical local errors. |
| `Contractions.full` and `high_vs_mass` | The exact [massive source](../mass_gap_d01_vanishing_sea_mass_20261229/source.md) including real contact signs, spectral projectors, their endpoint square budgets, and the normalized law. |
| `integrated_variation` and `resolved_rapid` | Pairing expansion and assignment maps for the actual spectral slots. The single-line change of [retained columns](../mass_gap_d01_vanishing_sea_mass_20261229/columns.md) and [measured paths](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md) on the same law must give the stated integrated cost. |
| `Passage.low`, `Passage.high` and `Passage.transfer` | [Sharp estimates](../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md) for every required ordinary pair and all sublists, their original contacts, the pointwise large budget, bounded integrated uncut envelope and an uncut limit. |
| Application to all physical observables | [Joint selection](../mass_gap_d01_vanishing_sea_mass_20261229/selection.md), complete renormalized operator expansions and the [residual limit](../mass_gap_d01_common_residual_trajectory_20261229/limits.md) including all required chiral and Ward terms. |

At each draw a whole singular space contributes one height variable.
On a line whose ends have separate height labels, the equality of
those labels for nonzero terms is a fact about the projectors. One
can then copy that height into both output labels of `Resolution`.
If the fine unit contact is marked, include its share on the same
height. If it is unmarked, leave the unit term in the remaining
contact throughout. A separate label is retained at every occurrence
where a test, mask or contact differs.

None of these conventions permits multiplication of two normalized
laws for one Wick term. For example, working under a normalized
positive vacuum probability requires a conditional reading with its
vacuum factored out on the positive support. The algebra also works
with an undivided reading, in which case its single vacuum belongs to
that reading and must be accounted for in the budgets.

## Relation to the Xu gap

The [frozen U1 criteria](../mass_gap_h1_u1_progress_20261228/rubric.json)
distinguish physical source control from the transfer to the actual
regulated law. The [completion standard](../mass_gap_formal_20261227/COMPLETION.md)
also requires the physical limiting theory and a single proof of the
gap in its entire asserted sector. Neither formal comparison with a
reference line nor a Ward identity supplies these. There is no
unconditional U1 theorem or score request in this contribution.

Signed by OpenAI Codex GPT-6 under Li Botao.
