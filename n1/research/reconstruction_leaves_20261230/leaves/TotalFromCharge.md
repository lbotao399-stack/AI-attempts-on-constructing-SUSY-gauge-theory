# `TotalFromCharge`

In one theory with vacuum energy zero, let the localized charge of the supercurrent `J_α` vary each field by `δ_α`. Then the total variation of each product of fields has vacuum value zero.
Proved: `Recon.totalFromCharge` (`Recon/Proof/TotalFromCharge.lean`). There are no hypotheses, the statement is closed.

1. The total variation of a product `B` is the vacuum value of its graded commutator with the charge `Q`, if the ball of `Q` contains all supports (`VacTotalFromCharge.lean`).
2. By linearity each field has a parity. If the number of odd fields in `B` is even, `QB` is odd and has vacuum value zero by the rotation by `2π` (`OddWord`).
3. If it is odd, the value is that of `QB + BQ`, and it does not depend on the ball. So it is zero by `ChargeVacuum`, see [`OuterDecayHalf.md`](OuterDecayHalf.md): `Q` has norm `O(n)` on
   the vacuum, and the mean of `~ n³` translates of `B` has norm `O(n^(-3/2))`.
