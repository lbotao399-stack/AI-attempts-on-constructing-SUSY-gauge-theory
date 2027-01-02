import OriginalActualCenteredCellLabelCount851

import Mathlib.Tactic

/-! Literal per-owner ancillary physical roster count. Every chosen
seed has ≤4 incident coarse vertices, one owner fiber. All physical
coarse sites are in its genuine union of native balls. Fine links
and determinant color slots count through the exact centered digit,
and shared predictor likelihood tag is one frame/one oriented bond. -/
namespace XuGap.ActualOwnerAncillaryCount851
open ActualGeneratedSeedGeometry851 ActualNativeFaceSelectorBall851
 ActualCenteredCellLabelCount851 ActualPhysicalRowPriceBinding851
 ActualChosenSeedSector851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance (m:ℕ)[NeZero m]:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m

variable {F B C K Flag:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq Flag]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

omit [NeZero n] [NeZero m] in
theorem actualFineOwnerLinksCount (L:ℕ)(hL:0<L)(hn:n=L*m)
    (S:Finset (NativeSite m))(A:Finset (ActualFiniteSU2OverlapU01.Link n))
    (hA:∀ e∈A,nativeCenteredParent (m:=m) L e.1∈S):
    A.card≤L^4*4*S.card:=by
  classical
  let parent:ActualFiniteSU2OverlapU01.Link n→NativeSite m:=fun e=>nativeCenteredParent (m:=m) L e.1
  have hsub:A.image parent⊆S:=by
    intro p hp
    obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hp
    exact hA e he
  rw [Finset.card_eq_sum_card_image parent A]
  calc
    _≤∑ _p∈A.image parent,L^4*4:=by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨e, he, _⟩ := Finset.mem_image.mp hp
      letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt e.1.1.isLt)⟩
      letI : NeZero m := ⟨by
        intro h
        have hn0 : n = 0 := by simp [hn,h]
        exact (NeZero.ne n) hn0⟩
      exact nativeFineLinkCountPerCell L hL hn _ p (fun e he=>(Finset.mem_filter.mp he).2)
    _≤_:=by
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
      exact (Nat.mul_le_mul_right (L^4*4) (Finset.card_le_card hsub)).trans_eq (mul_comm _ _)

omit [NeZero n] [NeZero m] in
theorem actualFineOwnerColorCount (L:ℕ)(hL:0<L)(hn:n=L*m)
    (S:Finset (NativeSite m))(A:Finset (ActualFiniteSU2OverlapU01.Slot n))
    (hA:∀ e∈A,nativeCenteredParent (m:=m) L e.1∈S):
    A.card≤L^4*12*S.card:=by
  classical
  let parent:ActualFiniteSU2OverlapU01.Slot n→NativeSite m:=fun e=>nativeCenteredParent (m:=m) L e.1
  have hsub:A.image parent⊆S:=by
    intro p hp
    obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hp
    exact hA e he
  rw [Finset.card_eq_sum_card_image parent A]
  calc
    _≤∑ _p∈A.image parent,L^4*12:=by
      apply Finset.sum_le_sum
      intro p _
      exact nativeFineColorCountPerCell L hL hn _ p (fun e he=>(Finset.mem_filter.mp he).2)
    _≤_:=by
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
      exact (Nat.mul_le_mul_right (L^4*12) (Finset.card_le_card hsub)).trans_eq (mul_comm _ _)

end
end XuGap.ActualOwnerAncillaryCount851
#print axioms XuGap.ActualOwnerAncillaryCount851.actualFineOwnerLinksCount
#print axioms XuGap.ActualOwnerAncillaryCount851.actualFineOwnerColorCount
