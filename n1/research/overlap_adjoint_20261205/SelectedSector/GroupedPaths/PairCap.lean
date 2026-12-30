import GroupedPaths.PairCosts

/-! The same single-slot budget controls both physical directions. The other endpoint is summed over all three lists, including the signed comparison unit. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
open OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  OriginalOffcapInheritedThreeListPair948
variable {Ω f c : Type} {α : ℝ} [Fintype f] [DecidableEq f]

variable {Pplus J Pc Pminus P : Paths Ω α f f} {rp rm sj p : ℝ}
variable (h : ArgumentBounds Pplus J Pc Pminus P rp rm sj p)

variable {M Mc : Paths Ω α f f} {b : ℝ} (hm : M.both b) (hc : Mc.both b)

variable (hb : 0 ≤ b)

include h hb hm hc in
theorem ArgumentBounds.pair_slot (i : ActualSlots f) :
    let A := pairPaths Pplus J Pc Pminus P M Mc
    let cost := slotCost rp rm sj p i * b * (max (rp*sj) rm + p + 1)
    A.row i ≤ cost ∧ A.transpose.row i ≤ cost := by
  intro A cost
  have k := h.pair_total hm hc i
  have hx := (creation Pplus J Pc).transpose.row_nn i
  have hy := (removal Pminus P).row_nn i
  have hu : 0 ≤ max (rp*sj) rm + p + 1 :=
    add_nonneg (add_nonneg (le_max_of_le_right h.neg) h.proj) zero_le_one
  have e : (creation Pplus J Pc).transpose.row i * b * (rm+p+1) +
        (removal Pminus P).row i * b * (rp*sj+p+1) ≤ cost := by
    have l : rm+p+1 ≤ max (rp*sj) rm + p + 1 :=
      add_le_add_left (add_le_add_left (le_max_right _ _) _) _
    have r : rp*sj+p+1 ≤ max (rp*sj) rm + p + 1 :=
      add_le_add_left (add_le_add_left (le_max_left _ _) _) _
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left l (mul_nonneg hx hb))
      (mul_le_mul_of_nonneg_left r (mul_nonneg hy hb))) ?_
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.slot i) hb) hu
  exact ⟨k.1.trans e, k.2.trans e⟩

include h hb hm hc in
theorem ArgumentBounds.pair_both :
    (pairPaths Pplus J Pc Pminus P M Mc).both
      (max (rp*sj + rm) (max p 1) * b * (max (rp*sj) rm + p + 1)) := by
  have hu : 0 ≤ max (rp*sj) rm + p + 1 :=
    add_nonneg (add_nonneg (le_max_of_le_right h.neg) h.proj) zero_le_one
  have cmp (i : ActualSlots f) := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (slot_max (rp := rp) (rm := rm) (sj := sj) (p := p) i) hb) hu
  exact ⟨fun i => (h.pair_slot hm hc hb i).1.trans (cmp i),
    fun i => (h.pair_slot hm hc hb i).2.trans (cmp i)⟩

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.ArgumentBounds.pair_slot
#print axioms XuGap.GroupedPaths.ArgumentBounds.pair_both
