import GroupedPaths.PairBlock

/-! Bounds in both directions for each of the three physical blocks. Raw letters have two live branches. An inherited or comparison slot has only one. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
open OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  OriginalOffcapInheritedThreeListPair948
variable {Ω f c : Type} {α : ℝ} [Fintype f] [DecidableEq f]

variable {Pplus J Pc Pminus P : Paths Ω α f f} {rp rm sj p : ℝ}

structure ArgumentBounds (Pplus J Pc Pminus P : Paths Ω α f f) (rp rm sj p : ℝ) : Prop where
  pos : 0 ≤ rp
  neg : 0 ≤ rm
  spin : 0 ≤ sj
  proj : 0 ≤ p
  plus : Pplus.both rp
  minus : Pminus.both rm
  charge : J.both sj
  occ : P.both p
  other : Pc.both p

variable (h : ArgumentBounds Pplus J Pc Pminus P rp rm sj p)

include h in
omit [DecidableEq f] in
theorem ArgumentBounds.raw : (Pplus.mul J).transpose.both (rp*sj) :=
  Paths.transpose_both (Paths.mul_both h.pos h.spin h.plus h.charge)

include h in
omit [DecidableEq f] in
theorem ArgumentBounds.incoming :
    (Pc.cols (Paths.zero : Paths Ω α f f)).both p ∧
    ((Paths.zero : Paths Ω α f f).rows P.adjoint).both p := by
  constructor
  · simpa only [add_zero] using
      (Paths.cols_both h.proj le_rfl h.other (Paths.zero_both (m := f) (n := f)))
  · simpa only [zero_add] using (Paths.rows_both le_rfl h.proj
      (Paths.zero_both (m := f) (n := f)) (Paths.adjoint_both h.occ))

theorem comparison :
    ((Paths.unit : Paths Ω α f f).cols (Paths.zero : Paths Ω α f f)).both 1 ∧
    ((Paths.zero : Paths Ω α f f).rows (Paths.unit : Paths Ω α f f)).both 1 := by
  constructor
  · simpa only [add_zero] using (Paths.cols_both zero_le_one le_rfl
      (Paths.unit_both (Ω := Ω) (α := α) (n := f)) (Paths.zero_both (n := f)))
  · simpa only [zero_add] using (Paths.rows_both le_rfl zero_le_one
      (Paths.zero_both (m := f)) (Paths.unit_both (Ω := Ω) (α := α) (n := f)))

def slotCost (rp rm sj p : ℝ) : ActualSlots f → ℝ
  | .inl _ => rp*sj + rm
  | .inr (.inl _) => p
  | .inr (.inr _) => 1

include h in
theorem ArgumentBounds.slot (i : ActualSlots f) :
    (creation Pplus J Pc).transpose.row i + (removal Pminus P).row i ≤
      slotCost rp rm sj p i := by
  rcases i with (i | ((i|i)|(i|i)))
  · exact add_le_add (h.raw.2 i) (h.minus.1 i)
  · change Pc.transpose.row i + (Paths.zero : Paths Ω α f f).row i ≤ p
    rw [Paths.zero_row, add_zero]
    exact h.other.2 i
  · change (Paths.zero : Paths Ω α f f).row i + P.transpose.row i ≤ p
    rw [Paths.zero_row, zero_add]
    exact h.occ.2 i
  · exact add_le_of_le_of_nonpos (Paths.unit_both (Ω := Ω) (α := α) (n := f) |>.2 i)
      (Paths.zero_both (Ω := Ω) (α := α) (m := f) (n := f) |>.1 i)
  · have u := (Paths.zero_both (Ω := Ω) (α := α) (m := f) (n := f)).2 i
    have v := (Paths.unit_both (Ω := Ω) (α := α) (n := f)).1 i
    exact (add_le_add u v).trans (zero_add (1 : ℝ)).le

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.ArgumentBounds
#print axioms XuGap.GroupedPaths.ArgumentBounds.raw
#print axioms XuGap.GroupedPaths.ArgumentBounds.incoming
#print axioms XuGap.GroupedPaths.comparison
#print axioms XuGap.GroupedPaths.slotCost
#print axioms XuGap.GroupedPaths.ArgumentBounds.slot
