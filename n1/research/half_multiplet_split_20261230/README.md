# `HalfMultiplet` without the rotations of `φ` and `R`

Source for the claim of 2026-12-31 on #1686 (`overlap_mass_scalar_20270101`). No PR is planned for this branch.

- `SplitHalf/Stmt.lean`: `HalfMultipletCore` = `Action.HalfMultiplet` without `φ_scalar` and `R_vector`; the condition `AxialName` on the name `R`; four closed statements.
- `Turns.lean`: the quarter turns on the explicit bilinears `plusRaw` and `λᵀ C γ_μ γ_5 λ` (`plusTurn`, `axialTurn`).
- `Spins.lean`: with the free frame in low dimension, the lifted quarter turns decide the rotation (`scalarOfTurns`, `vectorOfTurns`).
- `Compose.lean`, `All.lean`: `halfMultiplet` from `HalfMultipletCore`, `LatticeRotations`, `ShortDistanceFrame` and the conditions on the names; `core_of_half` is the converse.

Compiled in Lean 4.19 on 2026-12-30 against main `28d86ad38` with standard axioms. Not compiled against the present main, and not connected to a root theorem.
