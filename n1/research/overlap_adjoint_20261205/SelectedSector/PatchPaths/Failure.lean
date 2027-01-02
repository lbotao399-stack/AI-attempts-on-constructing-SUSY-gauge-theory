import PatchPaths.Success

/-! For the failed branch use the actual selected label and its eligibility. The witness used to prove availability need not be selected. -/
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

theorem failure (hs : ¬rawSiteOK432 G U y) (he : rawSiteEligible432 G U y (a y)) :
    ∃ c : SU2, (∑ i, distance (rawSelectedFrame432 G U a y i) (c * g i)) ≤
      (p:ℝ) * (Cn * AxialSupply.curvature R (base y) U p + links R (base y) U g) := by
  classical
  obtain ⟨c,hc⟩ := fallback R (base y) U g (rawAxial432 G U y (a y))
  simp only [rawSelectedFrame432,if_neg hs]
  refine ⟨c,hc.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Nat.cast_nonneg _))⟩
  rw [exact_links]
  exact he

end
end XuGap.PatchPaths
#print axioms XuGap.PatchPaths.failure
