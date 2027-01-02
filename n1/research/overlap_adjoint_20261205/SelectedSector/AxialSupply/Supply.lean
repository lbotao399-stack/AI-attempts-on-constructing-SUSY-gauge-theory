import AxialSupply.Estimate

/-! Instantiate the comparison at each fine center with the exact raw predictor, identity order and its own center normalization. The axial candidate exists even on successful sites. -/
namespace XuGap.AxialSupply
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
variable (hc : ((2*actualOldNativeT0Radius432 step.L step.J+1 : ℕ):ℝ) ≤ Cn)

include hc in
theorem eligible (U : Config (step.L*M.val)) (y : Site M.val) :
    ∃ a : ActualOldNativeT0Label432 step.L step.J, rawSiteEligible432 G U y (a,1) := by
  let R := actualOldNativeT0Radius432 step.L step.J
  let x := fineCenter step.L step.hL (n:=step.L*M.val) rfl y
  letI : NeZero (step.L*M.val) := ⟨Nat.mul_ne_zero step.hL.ne' M.ne_zero⟩
  exact root R x U (fun a : Box (2*R+1) =>
    (frame R x U a (actualOldNativeT0Root432 step.L step.J))⁻¹) (Nat.succ_pos _) hc

include hc in
theorem supply (U : Config (step.L*M.val)) (y : Site M.val) (_ : ¬rawSiteOK432 G U y) :
    ∃ t, rawSiteEligible432 G U y t := by
  obtain ⟨a,h⟩ := eligible step order z δF δQ Cn hc U y
  exact ⟨(a,1),h⟩

end
end XuGap.AxialSupply
#print axioms XuGap.AxialSupply.eligible
#print axioms XuGap.AxialSupply.supply
