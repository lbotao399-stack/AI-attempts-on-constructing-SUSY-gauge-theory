# `OnePoint` from `ScalarShift`

This is an exchange of one leaf for another, not a proof of a leaf. `OnePoint` says that the partition function of A, with the scalar `e^{-u₀}` taken out, is at least `e^{-A side⁴}` in all volumes.
`ScalarShift` compares two scalars and says nothing about partition functions: one lattice, read as two boxes of the family at the same bare coupling, has two scalars `u₀`, and they differ by at most a constant times the volume.

`Recon.OnePt.onePoint` proves `OnePoint` from `ScalarShift`, `TwistBound`, `SmallBoxes`, `CouplingShift` and `PartitionSize`; the last follows from `PartitionBound` and `CouplingRate`.
`Recon.ScalarEstimates.strong` puts it into the estimates of the family.

**New condition on the choice:** `lo + 4 C₁ ≤ hi`, where the final theorems of the DAG package ask for `lo + C₁ < hi`. The theorems of `lattice_gap_open_20261230` now ask for it (`hI`). In the notes `lo = 0`, `hi = R_x/8` and `C₁ < R_x/100`, so it holds there.

The argument is an induction on the period in steps of `lK`. If the bound failed on an interval of couplings for the larger box, the inequality of three lines (after the substitution `cosh`) would make the
partition function small on an interval of twice the length; `CouplingShift` moves a coupling of the larger box to one of the smaller box, where the bound is known, and `ScalarShift` compares the scalars.

A Lean proof of `TwistBound` must not use the target note, which rests on the lower bound, and a proof of `CouplingShift` must not use `OnePoint`.

| Part | What it says | File |
|---|---|---|
| `ScalarShift` | the new leaf | `Recon/Stmt/Scalar.lean` |
| `onePoint` | the induction | `Recon/Proof/OnePoint.lean` |
| `ScalarEstimates.strong` | the estimates of the family | `Recon/Compose/ScalarFamily.lean` |
