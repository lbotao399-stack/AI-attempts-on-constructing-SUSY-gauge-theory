import BlockNoise.Normalized

/-! The normalized mixture satisfies the same two bounds without any multiplicative factor for the number of tags. The input array is held fixed throughout the sum. -/
namespace XuGap.BlockNoise
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open ActualRepairReferenceMeasurable851 MeasureTheory
open ActualOldReverseRawTaggedPredictor432
variable {n m : ℕ} [NeZero n] [NeZero m]
variable {Patch Order TagA TagB Box Edge Face : Type} {JN : ℕ}
variable [Fintype Patch] [Fintype Order] [Fintype TagB] [Fintype Box]
    [Fintype TagA] [Fintype Edge] [Fintype Face]
variable (G : RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (hδ : G.δQ ≤ 1) (β κ : ℝ)
variable [Nonempty TagA] [Nonempty TagB] [Nonempty Box]
variable (cover : ∀ (U : Config n) (y : Site m),
  ¬rawSiteOK432 G U y → ∃ t, rawSiteEligible432 G U y t)
variable (h : 0 ≤ β*κ)

include cover in
theorem weighted_const (U : Config n) (r : ℝ) :
    (∑ a, ∑ b, actualOldNativeRawJointTagWeight432 G U a b * r) = r := by
  simp only [← Finset.sum_mul,actualOldNativeRawJointTagWeightUnit432 G U (cover U),one_mul]

include cover h in
theorem bounds (U : Config n) (V : Config m) :
    lower β κ m ≤ forward G hδ β κ U V ∧ forward G hδ β κ U V ≤ upper β κ m := by
  constructor
  · rw [← weighted_const G cover U (lower β κ m)]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (law_bounds β κ h (rawPredictor432 G U a b hδ) V).1
        (actualOldNativeRawJointTagWeightNonneg432 G U a b)
  · rw [← weighted_const G cover U (upper β κ m)]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (law_bounds β κ h (rawPredictor432 G U a b hδ) V).2
        (actualOldNativeRawJointTagWeightNonneg432 G U a b)

end
end XuGap.BlockNoise
#print axioms XuGap.BlockNoise.weighted_const
#print axioms XuGap.BlockNoise.bounds
