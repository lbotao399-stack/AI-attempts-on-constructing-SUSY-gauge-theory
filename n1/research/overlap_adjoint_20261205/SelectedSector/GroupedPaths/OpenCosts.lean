import GroupedPaths.SlotCosts

/-! The fine endpoint occurs in the column sum of the particle end and the row sum of the hole end. No reverse count is charged. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
open OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  OriginalOffcapInheritedThreeListPair948
variable {Ω f c : Type} {α : ℝ} [Fintype f] [DecidableEq f]

variable {Pplus J Pc Pminus P : Paths Ω α f f} {rp rm sj p : ℝ}
variable (h : ArgumentBounds Pplus J Pc Pminus P rp rm sj p)

omit [Fintype f] [DecidableEq f] in
theorem slot_max (i : ActualSlots f) : slotCost rp rm sj p i ≤ max (rp*sj + rm) (max p 1) := by
  rcases i with i|i|i
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

variable [Fintype c] {Ep : Paths Ω α c f} {Eh : Paths Ω α f c}
    {e : ℝ} (he : 0 ≤ e) (hp : Ep.transpose.cap e) (hh : Eh.cap e)

include h he hp hh in
theorem ArgumentBounds.open_slot (i : ActualSlots f) :
    (openPaths Pplus J Pc Pminus P Ep Eh).row i ≤ slotCost rp rm sj p i * e := by
  rw [openPaths, Paths.cols_row]
  refine le_trans (add_le_add (Ep.mul_transpose_row _ hp i) (Paths.mul_row _ Eh hh i)) ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (h.slot i) he

include h he hp hh in
theorem ArgumentBounds.open_cap :
    (openPaths Pplus J Pc Pminus P Ep Eh).cap (max (rp*sj + rm) (max p 1) * e) :=
  fun i => (h.open_slot he hp hh i).trans (mul_le_mul_of_nonneg_right (slot_max i) he)

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.slot_max
#print axioms XuGap.GroupedPaths.ArgumentBounds.open_slot
#print axioms XuGap.GroupedPaths.ArgumentBounds.open_cap
