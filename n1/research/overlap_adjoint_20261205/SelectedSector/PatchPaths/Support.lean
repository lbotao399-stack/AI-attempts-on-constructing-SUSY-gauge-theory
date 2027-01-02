import PatchPaths.Failure

/-! An actual failed sample is eligible whenever the physical tuple has nonzero weight. For a partial reverse product only the included keys may use this implication. -/
namespace XuGap.PatchPaths
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851 ActualOldReverseRawTaggedPredictor432
open ActualRepairCompatiblePair851 ActualFrameCompletedProjector851
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
variable {M : ℕ+} (step : ActualOrdinaryHistoryStep)
variable (order : Site M.val → FrameOrder)
     (z : Site M.val → FrameVec (ActualOldNativeT0Label432 step.L step.J)) (δF δQ Cn : ℝ)
variable (hδ : δQ ≤ 1) (sm : 0 < 1/2 - 20*δF^2) (β : ℝ)
local notation "NN" => (Nat.toPNat (step.L*M.val) (Nat.mul_pos step.hL M.pos))
local notation "G" => actualOldNativeLiteralT0RawGeometry432 (N:=NN) (M:=M) (step:=step)
  (hNM:=rfl) order z δF δQ Cn
open AxialCopies (distance)
variable [NeZero step.L]
local notation "I" => ActualOldNativeT0Label432 step.L step.J
local notation "A" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "R" => actualOldNativeT0Radius432 step.L step.J
local notation "p" => (2*R+1 : ℕ)
local notation "base" => fineCenter step.L step.hL (n:=step.L*M.val) rfl
variable (U : Config (step.L*M.val))
    (a : Site M.val → ActualOldNativeT0AxialTag432 step.L step.J)
    (y : Site M.val) (g : ActualOldNativeT0Label432 step.L step.J → SU2)
variable (b : Link M.val → ActualOldNativeT0BondTag432 step.L step.J)

omit [NeZero step.L] in
theorem support (hw : actualOldNativeRawJointTagWeight432 G U a b ≠ 0)
    (hf : ¬rawSiteOK432 G U y) : rawSiteEligible432 G U y (a y) := by
  classical
  by_contra h
  have e : actualOldNativeRawSiteBranchWeight432 G U y (a y) = 0 := by
    simp only [actualOldNativeRawSiteBranchWeight432,if_neg hf,if_neg h]
  apply hw
  rw [actualOldNativeRawJointTagWeight432,Finset.prod_eq_zero (Finset.mem_univ y) e,zero_mul]

include sm in
theorem either_branch (hn : 0 ≤ Cn)
    (he : ¬rawSiteOK432 G U y → rawSiteEligible432 G U y (a y)) :
    ∃ c : SU2, (∑ i, distance (rawSelectedFrame432 G U a y i) (c * g i)) ≤
      (p:ℝ) * (Cn * AxialSupply.curvature R (base y) U p + 4 * links R (base y) U g) := by
  by_cases h : rawSiteOK432 G U y
  · obtain ⟨c,hc⟩ := success step order z δF δQ Cn sm U a y g h
    rw [mul_left_comm] at hc
    refine ⟨c,hc.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ?_) (Nat.cast_nonneg _))⟩
    exact mul_nonneg hn (AxialSupply.curvature_nonneg _ _ _ _)
  obtain ⟨c,hc⟩ := failure step order z δF δQ Cn U a y g h (he h)
  refine ⟨c,hc.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Nat.cast_nonneg _))⟩
  exact le_mul_of_one_le_left (links_nonneg _ _ _ _) (by norm_num)

end
end XuGap.PatchPaths
#print axioms XuGap.PatchPaths.support
#print axioms XuGap.PatchPaths.either_branch
