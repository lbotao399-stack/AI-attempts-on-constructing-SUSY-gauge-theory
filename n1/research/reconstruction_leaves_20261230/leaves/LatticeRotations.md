# `LatticeRotations`

**This is an open leaf, not a proved one.** The files here show that it can replace two leaves of [`lattice_gap_dag_20261229`](../../lattice_gap_dag_20261229), `RotationsOnLabels` and `CurrentSpinHalf`.

What it says: on labels, the quarter turn of the lattice acts as `rot` of its lift does, up to labels with field 0 (`quarter`). The clause `reflected` is that of `RotationsOnLabels`, unchanged.

What the exchange costs: the clause `quarter` is stronger than what it replaces, and there are two new conditions on the data that have to be proved for the data of the notes:
`QuarterCovariant` (the renormalization commutes with the quarter turns; premise of the leaf) and `QuarterCurrent` (the labels of `J` are a vector-spinor under the quarter turns).

| Part | What it says | File |
|---|---|---|
| the lattice quarter turn | its action on polynomials, labels and lattice fields | `Recon/Stmt/QuarterMap.lean` |
| the texts | `LatticeRotations`, the two conditions, checks of the lift | `Recon/Stmt/Quarter.lean` |
| finite facts | weights in dimension at most 7/2, generation of `SL2 x SL2` | `Recon/Proof/QuarterWeights.lean` |
| `rotationsOnLabels`, `currentSpinHalf` | the two old leaves from the new one | `Recon/Compose/QuarterSpin.lean` |
| `labels_of_quarter`, `spin_of_quarter` | the same for the functions of the words | `Recon/Compose/QuarterRoot.lean` |

- `RotationsOnLabels.full_turn` is the fourth power of `quarter`. This needs that `rot` keeps the labels with field 0. That follows from the rotation invariance of the words (`WordRotationO`), which is proved before `full_turn` is used.
- `CurrentSpinHalf`: the formula holds for the quarter turns by `quarter` and `QuarterCurrent`. In dimension at most 7/2 the free multiplet has only weights with `|l| + |r| ≤ 3`, and there two diagonal quarter turns determine the weight.
  `ShortDistanceFrame` carries this over to the theory. So the formula holds for all diagonal matrices, and with one more quarter turn these generate the group. `HalfMultiplet` gives the dimension of `J`.
