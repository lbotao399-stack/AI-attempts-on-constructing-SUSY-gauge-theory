# `OuterDecayHalf`

If the vacuum energy is zero, the flux of the supercurrent `J_α` around one field tends to zero. So the numbers `c` in the Ward identity `WardBesideHalf` are zero.
Proved: `Recon.outerDecayHalf` (`Recon/Proof/OuterDecayHalf.lean`).
Hypotheses: the leaf `WardBesideHalf`, the convergence of ordered words (`SeparatedWordsO`), the facts about their limits (`LatticeFacts`), the limit theories (`Built`), and the clauses
of the list of names. The root theorems have all of them before they use this leaf.

The argument is for one limit theory and does not use a rate of decay on the lattice:

1. *The value is a constant.* The flux around the field is the vacuum value of the anticommutator of the field with the charge `Q` in a ball, and this does not depend on the ball
   (`FluxOfPair`, `WardConserves`). For an even field it is zero by the rotation by `2π` (`OddWord`).
2. *The charge is small on the vacuum.* Make the charge in a ball of radius `n` out of the translates of one bump. Then `‖QΩ‖² + ‖Q*Ω‖²` is a double sum of a function on `ℤ³` that has finite support
   and, because the vacuum energy is zero, sum zero. Only terms at the boundary are left, so it is `O(n²)` (`LatticeSum`, `Partition`, `ChargeNorm`).
3. *The mean of many translates is small on the vacuum.* Odd fields at spacelike distance anticommute. So the mean `B` of about `n³` translates of the field has `‖BΩ‖² + ‖B*Ω‖² = O(n⁻³)`
   (`WordNorm`).
4. The constant is the vacuum value of `QB + BQ`, hence at most `O(n) · O(n^(-3/2))`, hence zero (`ChargeVacuum`).

The statements are in `Recon/Stmt/Vacuum.lean`, the composition in `Recon/Compose/Vacuum.lean`. `ChargeVacuum` holds for a product of fields in place of one field.
