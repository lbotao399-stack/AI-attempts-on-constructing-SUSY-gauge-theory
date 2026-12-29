import Margins

noncomputable section
namespace Overlap.CellPairs
set_option maxHeartbeats 1000000

/-!
A rejected tuple contains a non-leading coordinate in an occupied
cell. The factor δ is charged before the sum over the coordinate
in the other slot. All variables are allowed to be correlated.
-/

variable {α β ι : Type*}

theorem sliced_loss (s : Finset α) (blocks : Finset β) (w : α → ℝ)
    (hit : β → α → Bool) (lost : α → Bool) (mass : β → ℝ)
    {δ : ℝ} (hd : 0 ≤ δ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (covered : ∀ i ∈ s, lost i = true → ∃ j ∈ blocks, hit j i = true)
    (localBound : ∀ j ∈ blocks, selectedMass s w (hit j) ≤ δ * mass j)
    (bessel : ∑ j ∈ blocks, mass j ≤ ∑ i ∈ s, w i) :
    selectedMass s w lost ≤ δ * ∑ i ∈ s, w i := by
  refine (mass_union s blocks w hit lost hw covered).trans ?_
  refine (Finset.sum_le_sum localBound).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left bessel hd

theorem crowding_loss (s : Finset α) (pairs : Finset ι) (w : α → ℝ)
    (collision : ι → α → Bool) (lost : α → Bool) {δ : ℝ}
    (count : (pairs.card : ℝ) * δ ≤ 1 / 64)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (covered : ∀ i ∈ s, lost i = true → ∃ j ∈ pairs, collision j i = true)
    (each : ∀ j ∈ pairs, selectedMass s w (collision j) ≤ δ * ∑ i ∈ s, w i) :
    selectedMass s w lost ≤ (∑ i ∈ s, w i) / 64 := by
  refine (mass_union s pairs w collision lost hw covered).trans ?_
  refine (Finset.sum_le_sum each).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  linarith [mul_le_mul_of_nonneg_right count (Finset.sum_nonneg hw)]

theorem cells_recover {mass margin interior rejected accepted : ℝ}
    (splitFrame : mass = margin + interior)
    (splitPairs : interior = rejected + accepted)
    (hMargin : margin ≤ mass / 8)
    (hCrowd : rejected ≤ mass / 64) :
    55 * mass / 64 ≤ accepted := by
  linarith

theorem cells_norm {total localNorm : ℝ}
    (hl : 0 ≤ localNorm) (reading : 55 * total ^ 2 / 64 ≤ localNorm ^ 2) :
    total ≤ 2 * localNorm := by
  by_contra! h
  nlinarith

/-- Three distinct coordinates in a cell cannot all occupy the two
    members of the designated quaternion line. -/
theorem third_slot {X : Type*} {x y z a b : X}
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    x = y ∨ x = z ∨ y = z := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl <;> simp

#print axioms Overlap.CellPairs.sliced_loss
#print axioms Overlap.CellPairs.crowding_loss
#print axioms Overlap.CellPairs.cells_recover
#print axioms Overlap.CellPairs.cells_norm
#print axioms Overlap.CellPairs.third_slot

end Overlap.CellPairs
