# One scalar for the field equation and a sparse choice of thin fields

[Theorem `from_lattice`](TargetThinNull/Root.lean) gives the fitted polynomial test, the bound $26+\dim(\mathrm{lowSpan}\,G)$ for the dimension of the first subspace, and approximation by that subspace on the selected array. This is a conditional generation result for the adjoint overlap construction. The starting points are [Schedule field equations, (13)–(15)](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md) and [Schedule generation, §8](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md).

* [`equivalent`](TargetThinNull/Equivalent.lean) characterizes an exact separated scalar identity by two finite lattice residuals. Both use the same scalar and the same vacuum. No estimate on the scalar is needed. The functions of the gauge field can be combined before the Berezin and Haar integrations.
* [`cancel`](TargetThinNull/Equation.lean) turns the two estimates for $G$ and the estimates for the equation $R$ into a discarded column for a whole list. The insertion is kept first. The lower polynomial is fixed before the spectator is chosen.
* [`coherent`](TargetThinNull/Coherent.lean) gives one sequence of linear maps approaching inclusion in operator norm in the full equation space. Only then do we take the top component. The projection can lose rank.
* [`original_of_sparse`](TargetThinNull/Sparse.lean) needs arbitrarily late usable levels for each prescribed error. It permits different levels for different finite tests. The physical cutoff and period selections remain fixed.

The [proof and source map](PROOF.md) details the analytic inputs to [`columns`](TargetThinNull/Columns.lean) and [`sparse`](TargetThinNull/Sparse.lean). The [verification record](RECEIPT.md) covers the [joint import](CheckThinNull.lean).

## Scope

The lattice fields have to realize the stated rows. In particular one still needs the field-equation decomposition, the actual estimates beside separated spectators, the ultraviolet spanning and direction statements, and the two other estimates on each cell. The construction also needs the bare family, null reference, quotient and symmetry registrations, the fitted lower labels and limit laws in the root theorem. The null reference is a distinct hypothesis. This packet supplies neither a full `OneInputs` witness nor a scoring change.
