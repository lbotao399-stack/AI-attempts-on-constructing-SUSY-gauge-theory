import GroupedPaths.WidthTransfer
import OriginalActualGeneratedComponentIntegrated851

/-! One selected marginal and the sum over the whole exterior basis. The real sum of norms estimates the complex coefficients without changing any signed integral. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators

open MeasureTheory
open scoped ENNReal
variable {Z Y : Type} [Fintype Y] (f : Y → Z → ℂ)

def allOutputs (z : Z) : ℂ := ((∑ y, ‖f y z‖ : ℝ) : ℂ)

theorem allOutputs_norm (z : Z) : ‖allOutputs f z‖ = ∑ y, ‖f y z‖ := by
  rw [allOutputs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem common_price (z : Z) (c d : ℂ) :
    ‖allOutputs (fun y z => c * f y z * d) z‖ = ‖c * allOutputs f z * d‖ := by
  simp only [allOutputs_norm, norm_mul, Finset.mul_sum, Finset.sum_mul]

variable [MeasurableSpace Z] (hf : ∀ y, Measurable (f y)) (ρ : Z → ℂ) (hρ : Measurable ρ)
    {μ : Measure Z}

include hf in
theorem allOutputs_measurable : Measurable (allOutputs f) := by
  have h := Finset.measurable_fun_sum (f := fun y z => ‖f y z‖) Finset.univ
    (fun y _ => (hf y).norm)
  exact Complex.continuous_ofReal.measurable.comp h

include hf hρ in
theorem output_integral :
    (∑ y, ∫⁻ z, ENNReal.ofReal ‖ρ z * f y z‖ ∂μ) =
      ∫⁻ z, ENNReal.ofReal ‖ρ z * allOutputs f z‖ ∂μ := by
  rw [← lintegral_finsetSum (f := fun y z => ENNReal.ofReal ‖ρ z * f y z‖) _ (fun y _ => (hρ.mul (hf y)).norm.ennreal_ofReal)]
  apply lintegral_congr
  intro z
  rw [norm_mul, allOutputs_norm, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  simp only [norm_mul]

include hf hρ in
theorem output_integrable {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (h : (∫⁻ z, ENNReal.ofReal ‖ρ z * allOutputs f z‖ ∂μ) ≤ L) :
    (∑ y, ∫⁻ z, ENNReal.ofReal ‖ρ z * f y z‖ ∂μ) ≤ L ∧
    (∀ y, Integrable (fun z => ρ z * f y z) μ) ∧
    ENNReal.ofReal (∑ y, ‖∫ z, ρ z * f y z ∂μ‖) ≤ L := by
  rw [← output_integral f hf ρ hρ] at h
  refine ⟨h, fun y => ⟨(hρ.mul (hf y)).aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_norm]
    exact lt_of_le_of_lt (Finset.single_le_sum (f := fun y =>
      ∫⁻ z, ENNReal.ofReal ‖ρ z * f y z‖ ∂μ) (fun _ _ => bot_le) (Finset.mem_univ y))
      (lt_of_le_of_lt h (lt_top_iff_ne_top.mpr hL))
  · rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    refine (Finset.sum_le_sum (fun y _ => ?_)).trans h
    simp only [ofReal_norm]
    exact enorm_integral_le_lintegral_enorm _

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.allOutputs
#print axioms XuGap.GroupedPaths.allOutputs_norm
#print axioms XuGap.GroupedPaths.common_price
#print axioms XuGap.GroupedPaths.allOutputs_measurable
#print axioms XuGap.GroupedPaths.output_integral
#print axioms XuGap.GroupedPaths.output_integrable
