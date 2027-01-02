import PathMaximum.One

/-! Start each block with the actual Wilson transition. The input can be arbitrarily rough. -/
namespace XuGap.PathMaximum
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
variable [NeZero step.L]
open PhysicalComparison (bonds fluctuation)
open PatchGap (Plaquette)
open MeasureTheory
open WilsonMoment (compact_int noise_cont)
open scoped Classical
variable (τ : Site M.val → FrameOrder)
    (odd : step.L = 2*(step.L/2)+1)
    (hc : ((2*actualOldNativeT0Radius432 step.L step.J+1 : ℕ):ℝ) ≤ Cn)
    (hJ : 0 < step.J) (hQ : 0 < δQ)
    {K : ℝ} (hk : 0 ≤ K)
    (hs : Cn ≤ K * ((2*actualOldNativeT0Radius432 step.L step.J+1:ℕ):ℝ))
    (ht : 0 < β*step.κ)
    (U : Config (step.L*M.val))
    (B : Finset (Link M.val)) (S : Finset (Plaquette M.val))
local notation "R" => actualOldNativeT0Radius432 step.L step.J
local notation "P" => (2*R+1+2*step.L)
local notation "C" => LiteralTree.price step Cn δQ P
local notation "D" => JointBox.unitCost step.J K δQ
local notation "out" => BlockNoise.forward G hδ β step.κ
local notation "cost" => fun V => TreeTail.total τ R P C U V B S step.hL D
local notation "keys" => (B ∪ bonds S)

local notation "test" => fun A V => β*step.κ/4 * TreeTail.total τ R P C A V B S step.hL D
local notation "gain" => centered test ((Real.sqrt 8)^(Finset.card keys))

include sm odd hc hJ hQ hk hs ht in
theorem literal : Law (linkMeasure M.val) out gain gain := by
  have t := BlockNoise.chain (AxialSupply.chain step order z δF δQ Cn hδ sm β hc ht.le)
  refine one (a:=test) t (continuous_const.mul (TreeTail.joint_cont τ R P C B S step.hL D))
    (by positivity) ?_
  intro A
  exact TreeTail.quarter step order z δF δQ Cn hδ sm β τ odd hc hJ hQ hk hs ht A B S

end
end XuGap.PathMaximum
#print axioms XuGap.PathMaximum.literal
