import WilsonMoment.Conditional

/-! Average in the conditional site and bond order. Zero joint likelihood terms are neutral, so the regional estimate only needs supported tags. -/
namespace XuGap.WilsonMoment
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

open BlockNoise (forward law)
variable (U : Config n)
    {v : Config m → ℝ} (hv : Continuous v) {A : ℝ}

include cover hv in
theorem mixture (hA : ∀ a b, actualOldNativeRawJointTagWeight432 G U a b ≠ 0 →
    (∫ V, law β κ (rawPredictor432 G U a b hδ) V * v V ∂linkMeasure m) ≤ A) :
    (∫ V, forward G hδ β κ U V * v V ∂linkMeasure m) ≤ A := by
  let w := actualOldNativeRawJointTagWeight432 G U
  let p := fun a b => law β κ (rawPredictor432 G U a b hδ)
  have i (a b) : Integrable (fun V => w a b * (p a b V * v V)) (linkMeasure m) :=
    (compact_int ((BlockNoise.fixed β κ _).mul hv)).const_mul _
  have e : (fun V => forward G hδ β κ U V * v V) =
      fun V => ∑ a, ∑ b, w a b * (p a b V * v V) := by
    funext V
    simp only [forward,Finset.sum_mul,mul_assoc,w,p]
  rw [e,integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => i a b))]
  refine le_trans ?_ (le_of_eq (BlockNoise.weighted_const G cover U A))
  refine Finset.sum_le_sum fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => i a b)]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [integral_const_mul]
  by_cases hz : w a b = 0
  · change w a b * _ ≤ w a b * _
    rw [hz,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hA a b hz) (actualOldNativeRawJointTagWeightNonneg432 G U a b)

end
end XuGap.WilsonMoment
#print axioms XuGap.WilsonMoment.mixture
