import BlockNoise.Single

/-! Integrate once over the complete positive coarse bond set. The normalization power counts physical links, before lifting or reversing any of their uses. -/
namespace XuGap.BlockNoise
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open ActualRepairReferenceMeasurable851 MeasureTheory
variable (β κ : ℝ) {m : ℕ}

def law (Q V : Config m) := ∏ e : Link m, weight β κ (V e*(Q e)⁻¹) / normalizer β κ

theorem formula (Q V : Config m) :
    law β κ Q V =
      Real.exp (-(β*κ) * ∑ e, chord (V e*(Q e)⁻¹)^2 / 2) /
        (normalizer β κ)^Fintype.card (Link m) := by
  rw [law,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
    Finset.mul_sum,Real.exp_sum]
  rfl

theorem law_positive (Q V : Config m) : 0 < law β κ Q V := by
  rw [formula]
  exact div_pos (Real.exp_pos _) (pow_pos (positive β κ) _)

theorem law_mass (Q : Config m) :
    (∫ V, law β κ Q V ∂linkMeasure m) = 1 := by
  unfold law linkMeasure
  rw [integral_fintype_prod_eq_prod (E:=fun _ : Link m => SU2)
    (fun e v => weight β κ (v*(Q e)⁻¹) / normalizer β κ)]
  simp [translated]

theorem continuous_law : Continuous (Function.uncurry (law β κ (m:=m))) := by
  unfold Function.uncurry law
  exact continuous_finsetProd _ fun e _ => ((weight_cont β κ).comp
    (((continuous_apply e).comp continuous_snd).mul
      ((continuous_apply e).comp continuous_fst).inv)).div_const _

theorem fixed (Q : Config m) : Continuous (law β κ Q) :=
  continuous_finsetProd _ fun e _ => ((weight_cont β κ).comp
    ((continuous_apply e).mul (continuous_const (y:=(Q e)⁻¹)))).div_const _

theorem law_measurable {X : Type} [MeasurableSpace X] {f g : X → Config m}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => law β κ (f x) (g x) := by
  unfold law
  exact Finset.measurable_prod _ fun e _ => ((weight_cont β κ).measurable.comp
    (((measurable_pi_apply e).comp hg).mul ((measurable_pi_apply e).comp hf).inv)).div_const _

theorem finite (m : ℕ) : IsFiniteMeasure (linkMeasure m) := by
  unfold linkMeasure
  infer_instance

theorem integrable (Q : Config m) : Integrable (law β κ Q) (linkMeasure m) := by
  haveI := finite m
  exact (fixed β κ Q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end
end XuGap.BlockNoise
#print axioms XuGap.BlockNoise.law
#print axioms XuGap.BlockNoise.formula
#print axioms XuGap.BlockNoise.law_positive
#print axioms XuGap.BlockNoise.law_mass
#print axioms XuGap.BlockNoise.continuous_law
#print axioms XuGap.BlockNoise.fixed
#print axioms XuGap.BlockNoise.law_measurable
#print axioms XuGap.BlockNoise.finite
#print axioms XuGap.BlockNoise.integrable
