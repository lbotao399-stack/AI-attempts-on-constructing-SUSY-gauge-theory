import XuGap.OriginalCompactNoise944
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace XuGap
open MeasureTheory Set
noncomputable section
def originalCompactNoiseRadial944 (y x:ℝ):ℝ:=
  Real.exp (-y*originalCompactNoisePrice944 x)*Real.sin x^2
def originalCompactNoiseZ944 (y:ℝ):ℝ:=
  ∫ x in (0:ℝ)..Real.pi,originalCompactNoiseRadial944 y x
def originalCompactNoiseM944 (y:ℝ) (k:ℕ):ℝ:=
  ∫ x in (0:ℝ)..Real.pi,(originalCompactNoisePrice944 x)^k*
    originalCompactNoiseRadial944 y x

theorem originalCompactNoiseRadialContinuous944 (y:ℝ):
    Continuous (originalCompactNoiseRadial944 y):=by
  unfold originalCompactNoiseRadial944 originalCompactNoisePrice944
  fun_prop

theorem originalCompactNoiseZLowerRadius944 (y R:ℝ) (hy:0≤y)
    (hR:0≤R) (hπ:R≤Real.pi/2) (hyR:y*R^2≤1):
    (Real.exp (-1/2)*(2/Real.pi)^2)*(R^3/3)≤originalCompactNoiseZ944 y:=by
  let C:=Real.exp (-1/2)*(2/Real.pi)^2
  have hcont:Continuous (fun x:ℝ=>C*x^2):=by fun_prop
  have hrad:=originalCompactNoiseRadialContinuous944 y
  have hpt:∀ x∈Icc 0 R,C*x^2≤originalCompactNoiseRadial944 y x:=by
    intro x hx
    have xx:=pow_le_pow_left₀ hx.1 hx.2 2
    have hxπ:x≤Real.pi/2:=hx.2.trans hπ
    have hh:=mul_le_mul_of_nonneg_left xx hy
    have hp: y*originalCompactNoisePrice944 x≤1/2:=by
      have pp:=mul_le_mul_of_nonneg_left
        (originalCompactNoiseChord944 x hx.1 (hxπ.trans (by linarith [Real.pi_pos]))).2 hy
      linarith
    have hE:Real.exp (-1/2)≤Real.exp (-y*originalCompactNoisePrice944 x):=by
      apply Real.exp_le_exp.mpr
      linarith
    have hsin:=originalCompactNoiseHaarLower944 x hx.1 hxπ
    unfold C originalCompactNoiseRadial944
    rw [mul_assoc,←mul_pow]
    exact mul_le_mul hE hsin (sq_nonneg _) (Real.exp_nonneg _)
  have hInt:=intervalIntegral.integral_mono_on hR (hcont.intervalIntegrable (μ:=volume) 0 R)
    (hrad.intervalIntegrable (μ:=volume) 0 R) hpt
  rw [intervalIntegral.integral_const_mul,integral_pow] at hInt
  norm_num at hInt
  refine hInt.trans ?_
  unfold originalCompactNoiseZ944
  rw [←intervalIntegral.integral_add_adjacent_intervals (hrad.intervalIntegrable (μ:=volume) 0 R)
    (hrad.intervalIntegrable (μ:=volume) R Real.pi)]
  apply le_add_of_nonneg_right
  exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
    (fun x _=>mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))

theorem originalCompactNoiseZLower944 (y:ℝ) (hy:1≤y):
    (Real.exp (-1/2)*(2/Real.pi)^2)*((Real.sqrt y)⁻¹^3/3)≤originalCompactNoiseZ944 y:=by
  have hy0:0<y:=by linarith
  have hs:0<Real.sqrt y:=Real.sqrt_pos.2 hy0
  have h1:1≤Real.sqrt y:=by
    simpa using Real.sqrt_le_sqrt hy
  apply originalCompactNoiseZLowerRadius944 y (Real.sqrt y)⁻¹ hy0.le (inv_nonneg.mpr hs.le)
  · exact (inv_le_one_of_one_le₀ h1).trans (by linarith [Real.two_le_pi])
  · rw [inv_pow,Real.sq_sqrt hy0.le,mul_inv_cancel₀ hy0.ne']
  
theorem originalCompactNoiseMomentPoint944 (y x:ℝ) (hy:0≤y) (hx:0≤x) (hπ:x≤Real.pi) (k:ℕ):
    (originalCompactNoisePrice944 x)^k*originalCompactNoiseRadial944 y x≤
      (1/2:ℝ)^k*(x^(2*k+2)*Real.exp (-(2/Real.pi^2*y)*x^2)):=by
  have hprice:=originalCompactNoiseChord944 x hx hπ
  have hnon:0≤originalCompactNoisePrice944 x:=
    (mul_nonneg (by positivity) (sq_nonneg _)).trans hprice.1
  have hp:=pow_le_pow_left₀ hnon hprice.2 k
  have he:Real.exp (-y*originalCompactNoisePrice944 x)≤
      Real.exp (-(2/Real.pi^2*y)*x^2):=by
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_left hprice.1 hy
    linarith only [hh]
  have hsin:=originalCompactNoiseHaarUpper944 x
  unfold originalCompactNoiseRadial944
  refine (mul_le_mul hp (mul_le_mul he hsin (sq_nonneg _) (Real.exp_nonneg _))
    (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) (pow_nonneg (by positivity) _)).trans_eq ?_
  rw [show x^2/2=(1/2:ℝ)*x^2 by ring,mul_pow,pow_add,pow_mul]
  ac_rfl
  

#print axioms originalCompactNoiseZLowerRadius944
#print axioms originalCompactNoiseZLower944
#print axioms originalCompactNoiseMomentPoint944
end
end XuGap
