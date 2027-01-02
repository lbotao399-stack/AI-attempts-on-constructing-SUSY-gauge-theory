import NativeTags.Weight
import Mathlib.MeasureTheory.Integral.Pi

/-! The one-link Wilson density uses the original half squared fundamental chord. Its partition is strictly positive for every finite real input. Translation of the integration variable takes place at fixed predictor. -/
namespace XuGap.BlockNoise
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open ActualRepairReferenceMeasurable851 MeasureTheory
variable (β κ : ℝ) {m : ℕ}

def weight (u : SU2) := Real.exp (-(β*κ) * (chord u^2 / 2))

def normalizer := ∫ u, weight β κ u ∂gaugeHaar

theorem weight_cont : Continuous (weight β κ) :=
  (continuous_const.mul ((chordContinuous.pow 2).div_const 2)).rexp

theorem positive : 0 < normalizer β κ := by
  have e : Function.support (weight β κ) = Set.univ := by
    ext u
    exact iff_of_true (Real.exp_pos _).ne' (Set.mem_univ _)
  unfold normalizer
  rw [integral_pos_iff_support_of_nonneg (f:=weight β κ) (μ:=gaugeHaar) (fun _ => (Real.exp_pos _).le)
    ((weight_cont β κ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    e,measure_univ]
  exact zero_lt_one

theorem translated (q : SU2) :
    (∫ v, weight β κ (v*q⁻¹) / normalizer β κ ∂gaugeHaar) = 1 := by
  haveI := TreePaths.right
  rw [integral_div,integral_mul_right_eq_self (weight β κ) q⁻¹]
  exact div_self (positive β κ).ne'

end
end XuGap.BlockNoise
#print axioms XuGap.BlockNoise.weight
#print axioms XuGap.BlockNoise.normalizer
#print axioms XuGap.BlockNoise.weight_cont
#print axioms XuGap.BlockNoise.positive
#print axioms XuGap.BlockNoise.translated
