import BlockNoise.Mixture

/-! Measurability uses uniqueness for site frames. Normalization additionally requires a nonempty set of eligible labels on failed sites, with no regularity assumption on a choice of such a label. -/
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

theorem section_integrable (U : Config n) : Integrable (forward G hδ β κ U) (linkMeasure m) := by
  haveI := finite m
  exact (continuous_section G hδ β κ U).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem measurable [Nonempty Order] (R : NativeTags.Paired G) :
    Measurable (Function.uncurry (forward G hδ β κ)) := by
  unfold Function.uncurry forward
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
  exact ((NativeTags.joint G R a b).comp measurable_fst).mul
    (law_measurable β κ ((NativeTags.predictor G R a b hδ).comp measurable_fst) measurable_snd)

variable [Nonempty TagA] [Nonempty TagB] [Nonempty Box]

theorem mass (U : Config n) (h : ∀ y : Site m, ¬rawSiteOK432 G U y →
    ∃ t, rawSiteEligible432 G U y t) :
    (∫ V, forward G hδ β κ U V ∂linkMeasure m) = 1 := by
  have h₀ (a : Site m → TagA) (b : Link m → TagB) :=
    (integrable β κ (rawPredictor432 G U a b hδ)).const_mul
      (actualOldNativeRawJointTagWeight432 G U a b)
  unfold forward
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => h₀ a b]
  refine Eq.trans ?_ (actualOldNativeRawJointTagWeightUnit432 G U h)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => h₀ a b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul,law_mass,mul_one]

end
end XuGap.BlockNoise
#print axioms XuGap.BlockNoise.section_integrable
#print axioms XuGap.BlockNoise.measurable
#print axioms XuGap.BlockNoise.mass
