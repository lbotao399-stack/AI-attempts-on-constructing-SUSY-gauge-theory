import XuGap.ActualLineConvolution
import Mathlib.Analysis.Distribution.FourierSchwartz
noncomputable section
open MeasureTheory
open scoped FourierTransform SchwartzMap InnerProductSpace
namespace XuGap

theorem actualLineConvolution_fourier (v : Momentum) (u : 𝓢(ℝ,ℂ)) (f : 𝓢(Momentum,ℂ)) (p : Momentum) :
    𝓕 (actualLineConvolution v u f) p = (𝓕 ⇑f p)*(𝓕 ⇑u ⟪v,p⟫_ℝ) := by
  let phase : Momentum → ℂ := fun x => ↑(Real.fourierChar (-⟪x,p⟫_ℝ))
  have hphase (x : Momentum) : ‖phase x‖=1 := Circle.norm_coe _
  have hI : Integrable (fun z : ℝ × Momentum => phase z.2 * (u z.1 * f (z.2-z.1 • v)))
      (volume.prod volume) := by
    apply (actualLineConvolution_jointIntegrable v u f).mono
    · exact (by fun_prop : Continuous (fun z : ℝ × Momentum => phase z.2 * (u z.1*f (z.2-z.1 • v)))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z => by rw [norm_mul,hphase,one_mul]
  rw [Real.fourierIntegral_eq]
  change (∫ x : Momentum, phase x*(∫ t : ℝ, u t*f (x-t • v))) = _
  simp_rw [← integral_const_mul]
  have hI' : Integrable (Function.uncurry (fun (x : Momentum) (t : ℝ) => phase x*(u t*f (x-t • v)))) (volume.prod volume) := hI.swap
  rw [integral_integral_swap hI']
  have hT (t : ℝ) : (∫ x : Momentum, phase x*(u t * f (x-t • v))) =
      u t * (↑(Real.fourierChar (-t*⟪v,p⟫_ℝ)) * 𝓕 ⇑f p) := by
    simp_rw [mul_left_comm (phase _),integral_const_mul]
    congr 1
    have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
      (volume : Measure Momentum) (innerₗ Momentum) (⇑f) (-(t • v))) p
    change 𝓕 ((⇑f) ∘ fun x : Momentum => x + -(t • v)) p = _ at h
    rw [Real.fourierIntegral_eq] at h
    simpa only [Function.comp_apply,← sub_eq_add_neg,real_inner_smul_left,inner_neg_left,neg_mul,
      Circle.smul_def,smul_eq_mul, innerₗ_apply, Real.fourierIntegral, phase] using h
  simp_rw [hT]
  have heq : (fun t : ℝ => u t*(↑(Real.fourierChar (-t*⟪v,p⟫_ℝ)) * 𝓕 ⇑f p)) =
      fun t => (↑(Real.fourierChar (-t*⟪v,p⟫_ℝ)) * u t) * 𝓕 ⇑f p := by
    funext t
    ring
  rw [heq,integral_mul_const,mul_comm]
  congr 1
  rw [Real.fourierIntegral_eq]
  apply integral_congr_ae
  filter_upwards with t
  simp [Circle.smul_def,smul_eq_mul,mul_comm t]

#print axioms XuGap.actualLineConvolution_fourier
end XuGap
