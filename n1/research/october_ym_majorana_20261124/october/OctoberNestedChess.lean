-- SPDX-License-Identifier: Apache-2.0
import YM.Cells.Embedded

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Function Cells Lattice Wilson
open scoped BigOperators

/-- Reflection in a common fine/coarse lattice cut preserves the copy identity,
including the conjugation of the local observable. -/
theorem common_cut_copy {G : Gauge} {n : Side} (T U : Tiling n)
    (p i : T.Cell) (r j : U.Cell) (a : Axis) (cut : T.bandCut p a = U.bandCut r a)
    (F Q : Config G n → ℂ) (sameCopy : T.copy i F = U.copy j Q) :
    T.copy (T.mate p a i) F = U.copy (U.mate r a j) Q := by
  funext X
  rw [T.opposite, U.opposite, sameCopy, cut]

/-- Monotonicity for a specified nested chessboard embedding. Taking the
coarse root cancels precisely the number of occupied fine cells. -/
theorem nested_cell_price {G : Gauge} {n : Side} (T U : Tiling n)
    {β : ℝ} (H : Seam G n β) (a : T.Cell → U.Cell) (ha : Injective a)
    (F Q : Config G n → ℂ) (localQ : Interior (U.chamber 0) Q)
    (copies : ∀ i, T.copy i F = U.copy (a i) Q) :
    T.rootTest β F ≤ U.rootTest β Q := by
  apply le_of_pow_le_pow_left₀ T.cells_positive.ne' (U.root_nonneg β Q)
  rw [T.powering]
  unfold Tiling.rootPower Tiling.fullAt
  simp_rw [copies]
  simpa using U.planted H a ha (fun _ => Q) (fun _ => localQ)

end YM.OctoberReview
#print axioms YM.OctoberReview.common_cut_copy
#print axioms YM.OctoberReview.nested_cell_price
