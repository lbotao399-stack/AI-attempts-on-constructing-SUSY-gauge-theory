import AxialSupply.Supply

/-! All numerical kernels with these thresholds are normalized. The mass, orientation and site conditions contain no existential geometric supplier. -/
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
variable (hk : 0 ≤ β * step.κ)

include hc sm hk in
theorem chain : BlockNoise.Chain 1 (BlockNoise.forward G hδ β step.κ) :=
  LiteralPatch.step_chain step order z δF δQ Cn hδ sm β
    (supply step order z δF δQ Cn hc) hk

include hc sm hk in
theorem law : BlockNoise.Transition (BlockNoise.forward G hδ β step.κ) :=
  BlockNoise.chain (chain step order z δF δQ Cn hδ sm β hc hk)

end
end XuGap.AxialSupply
#print axioms XuGap.AxialSupply.chain
#print axioms XuGap.AxialSupply.law
