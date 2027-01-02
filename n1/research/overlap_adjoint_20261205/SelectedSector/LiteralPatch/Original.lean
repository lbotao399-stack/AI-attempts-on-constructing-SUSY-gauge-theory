import LiteralPatch.Step

/-! The kernel coupling, predictor and all site and bond tags are those of the same step. At each output the random tree expression has the original unnormalized signed word as its input. -/
namespace XuGap.LiteralPatch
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
variable (cover : ∀ (U : Config (step.L*M.val)) y, ¬rawSiteOK432
      (actualOldNativeLiteralT0RawGeometry432
        (N:=Nat.toPNat (step.L*M.val) (Nat.mul_pos step.hL M.pos)) (M:=M) (step:=step)
        (hNM:=rfl) order z δF δQ Cn) U y →
    ∃ t, rawSiteEligible432
      (actualOldNativeLiteralT0RawGeometry432
        (N:=Nat.toPNat (step.L*M.val) (Nat.mul_pos step.hL M.pos)) (M:=M) (step:=step)
        (hNM:=rfl) order z δF δQ Cn) U y t)
    (hk : 0 ≤ β*step.κ)

open MeasureTheory
open TreePaths (edges slice haar retained)
variable [NeZero step.L] (odd : step.L = 2*(step.L/2)+1)
    (V : Config M.val) (γ μ : ℝ) {k : ℕ}
    (f : Config (step.L*M.val) → Fin k → Slot (step.L*M.val) → ℂ)
    (hf : ∀ i, BareBound.BoundedRow (fun U => f U i))

include sm cover hk odd hf in
theorem literal_mark :
    (∑ ρ : Site M.val → FrameOrder, (∏ y, actualOldUniformReference432 FrameOrder (ρ y)) •
      (∫ v, ∫ t, atOutput ρ (BlockNoise.forward G hδ β step.κ) V γ μ f (t,v)
        ∂haar (edges ρ step.L) ∂haar (retained (edges ρ step.L)))) =
    BlockNoise.push (BlockNoise.forward G hδ β step.κ) (WeightedTree.signed γ μ f) V := by
  choose C hC using fun i => (hf i).2
  exact random_tree odd _ (unchanged step order z δF δQ Cn hδ sm β) V γ μ f
    (step_law step order z δF δQ Cn hδ sm β cover hk)
    (BareBound.bounded γ μ f (B:=C) (fun i => (hf i).1) (fun U i => hC i U)
      (BareBound.majorana μ))

include sm cover hk odd in
theorem literal_vacuum (σ : Site M.val → FrameOrder) :
    BlockNoise.push (BlockNoise.forward G hδ β step.κ) (WeightedTree.partition γ μ) V =
      ∫ v, BlockNoise.forward G hδ β step.κ (slice (edges σ step.L) v) V •
        WeightedTree.partition γ μ (slice (edges σ step.L) v)
        ∂haar (retained (edges σ step.L)) :=
  scalar σ odd _ (unchanged step order z δF δQ Cn hδ sm β) V
    (step_law step order z δF δQ Cn hδ sm β cover hk) γ μ

end
end XuGap.LiteralPatch
#print axioms XuGap.LiteralPatch.literal_mark
#print axioms XuGap.LiteralPatch.literal_vacuum
