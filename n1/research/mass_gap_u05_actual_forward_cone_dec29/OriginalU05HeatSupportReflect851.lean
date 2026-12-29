import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
namespace XuGap.NativeSchwartz
open Filter MeasureTheory
variable {A : Type*} [MeasurableSpace A]
/-- Positive heat multipliers cannot erase a spectral region: apply this
to the exterior-cone restriction of the same original positive vector
spectral measure, so an earlier time-shifted word has the same support. -/
theorem originalU05HeatSupportReflect851 (μ : Measure A) (E : A → ℝ) (s : ℝ)
    (hi : Integrable (fun a => Real.exp (-2*s*E a)) μ)
    (hz : ∫ a, Real.exp (-2*s*E a) ∂μ = 0) : μ = 0 := by
  have hAE := (integral_eq_zero_iff_of_nonneg
    (fun a => (Real.exp_pos (-2*s*E a)).le) hi).mp hz
  have hfalse : ∀ᵐ a ∂μ, False := hAE.mono fun a ha => (Real.exp_ne_zero _) ha
  exact Measure.measure_univ_eq_zero.mp (by simpa using ae_iff.mp hfalse)

#print axioms originalU05HeatSupportReflect851
end XuGap.NativeSchwartz
