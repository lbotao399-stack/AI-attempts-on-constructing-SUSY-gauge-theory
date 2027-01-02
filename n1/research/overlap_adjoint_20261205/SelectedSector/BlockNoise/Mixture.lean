import BlockNoise.Envelope

/-! Sum over entire physical site tuples and entire bond tuples, conditional on those sites. The equivalent uniform-reference expression retains the exact reverse likelihood of each key. -/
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

def forward (U : Config n) (V : Config m) :=
  ∑ a, ∑ b, actualOldNativeRawJointTagWeight432 G U a b *
    law β κ (rawPredictor432 G U a b hδ) V

theorem relative [Nonempty TagA] [Nonempty TagB] (U : Config n) (V : Config m) :
    forward G hδ β κ U V =
      ∑ a : Site m → TagA, ∑ b : Link m → TagB,
       ((∏ y, actualOldUniformReference432 TagA (a y))*
        (∏ e, actualOldUniformReference432 TagB (b e))) *
        ((∏ k, actualOldNativeRawReverseLikelihood432 G U a b k) *
          law β κ (rawPredictor432 G U a b hδ) V) := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc,actualOldNativeRawJointTagRelativeFactor432 G U a b]

theorem continuous_section (U : Config n) : Continuous (forward G hδ β κ U) := by
  unfold forward
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    continuous_const.mul (fixed β κ (rawPredictor432 G U a b hδ))

theorem nonnegative (U : Config n) (V : Config m) : 0 ≤ forward G hδ β κ U V :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg
    (actualOldNativeRawJointTagWeightNonneg432 G U a b) (law_positive β κ _ _).le

end
end XuGap.BlockNoise
#print axioms XuGap.BlockNoise.forward
#print axioms XuGap.BlockNoise.relative
#print axioms XuGap.BlockNoise.continuous_section
#print axioms XuGap.BlockNoise.nonnegative
