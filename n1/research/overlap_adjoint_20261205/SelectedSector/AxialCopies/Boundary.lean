import AxialCopies.Cell

/-! The lifted quotient gains one coarse step exactly on a carry. Moving in a different direction preserves the crossing test. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (parent distance_le distance_self distance_symm distance_add distance_reverse)
variable {l m : ℕ} [NeZero l] [NeZero m] {o : Index}
    {x y : Site (l*m)} {i j : Fin 4}

theorem other (h : j ≠ i) :
    anchor (advance x i) j = anchor x j := by
  rw [SignedRows.forward_site,if_neg h,add_zero]

theorem transverse (h : j ≠ i) :
    crosses l m o (advance x i) j ↔ crosses l m o x j := by
  simp only [crosses,Guarded.offset,other h]

theorem carry_at (x : Site (l*m)) (i : Fin 4) :
    parent l m o (anchor (advance x i)) i =
      parent l m o (anchor x) i + if crosses l m o x i then 1 else 0 := by
  let v : ℤ := (anchor x i).val + o i
  have z : ((((anchor (advance x i) i).val : ℤ) + o i : ℤ) : ZMod (l*m)) =
      ((v+1:ℤ) : ZMod (l*m)) := by
    simp [v,SignedRows.forward_site,add_right_comm]
  change _ = ((v/l:ℤ):ZMod m) + _
  rw [show parent l m o (anchor (advance x i)) i = _ from OccupiedCover.quotient_mod z,
    carry,Int.cast_add]
  by_cases h : crosses l m o x i
  · rw [if_pos h,if_pos (last_offset.mp h),Int.cast_one]
  · rw [if_neg h,if_neg (mt last_offset.mpr h),Int.cast_zero]

theorem cell_advance (x : Site (l*m)) (i : Fin 4) :
    cell l m o (advance x i) =
      if crosses l m o x i then advance (cell l m o x) i else cell l m o x := by
  apply Guarded.anchor_injective
  funext j
  rw [cell_at]
  by_cases h : j = i
  · subst j
    rw [carry_at]
    split <;> simp [SignedRows.forward_site,cell_at, *]
  have e : parent l m o (anchor (advance x i)) j = parent l m o (anchor x) j := by
    simp only [parent,other h]
  rw [e]
  split <;> simp [SignedRows.forward_site,cell_at,h]

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.other
#print axioms XuGap.AxialCopies.transverse
#print axioms XuGap.AxialCopies.carry_at
#print axioms XuGap.AxialCopies.cell_advance
