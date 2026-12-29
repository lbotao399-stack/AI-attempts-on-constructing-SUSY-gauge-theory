import XuGap.OriginalCompactNoiseMoments944

namespace XuGap
open MeasureTheory Set Filter
noncomputable section

def originalNoiseGaussian944 (k:ℕ) (x:ℝ):ℝ:=
  x^(2*k+2)*Real.exp (-(2/Real.pi^2)*x^2)

theorem originalNoiseGaussianIntegrable944 (k:ℕ):
    Integrable (originalNoiseGaussian944 k) volume:=by
  unfold originalNoiseGaussian944
  simpa only [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq (b:=2/Real.pi^2) (by positivity)
      (s:=((2*k+2:ℕ):ℝ)) (by
        have hh:0≤((2*k+2:ℕ):ℝ):=by positivity
        linarith)

theorem originalNoiseGaussianNonneg944 (k:ℕ) (x:ℝ):
    0≤originalNoiseGaussian944 k x:=by
  unfold originalNoiseGaussian944
  rw [pow_add,pow_mul]
  positivity

theorem originalCompactNoiseMUpper944 (y:ℝ) (hy:0<y) (k:ℕ):
    originalCompactNoiseM944 y k≤
      (1/2:ℝ)^k*(Real.sqrt y)⁻¹^(2*k+3)*(∫ x,originalNoiseGaussian944 k x ∂volume):=by
  let a:=Real.sqrt y
  have ha:0<a:=Real.sqrt_pos.mpr hy
  have ha2:a^2=y:=Real.sq_sqrt hy.le
  let f:=fun x:ℝ=>(originalCompactNoisePrice944 x)^k*originalCompactNoiseRadial944 y x
  let g:=fun x:ℝ=>(1/2:ℝ)^k*(x^(2*k+2)*Real.exp (-(2/Real.pi^2*y)*x^2))
  have hf:Continuous f:=by
    unfold f originalCompactNoiseRadial944 originalCompactNoisePrice944
    fun_prop
  have hg:Continuous g:=by unfold g;fun_prop
  have hInt:=intervalIntegral.integral_mono_on Real.pi_pos.le
    (hf.intervalIntegrable (μ:=volume) 0 Real.pi)
    (hg.intervalIntegrable (μ:=volume) 0 Real.pi)
    (fun x hx=>originalCompactNoiseMomentPoint944 y x hy.le hx.1 hx.2 k)
  change originalCompactNoiseM944 y k≤_ at hInt
  refine hInt.trans ?_
  have heq:∀ x,g x=((1/2:ℝ)^k*a⁻¹^(2*k+2))*originalNoiseGaussian944 k (a*x):=by
    intro x
    unfold g originalNoiseGaussian944
    rw [mul_pow,show -(2/Real.pi^2*y)*x^2=-(2/Real.pi^2)*(a*x)^2 by rw [←ha2];ring]
    have hc:(a⁻¹^(2*k+2))*a^(2*k+2)=1:=by
      rw [←mul_pow,inv_mul_cancel₀ ha.ne',one_pow]
    calc
      _=(1/2:ℝ)^k*(x^(2*k+2)*Real.exp (-(2/Real.pi^2)*(a*x)^2)):=rfl
      _=((1/2:ℝ)^k*(a⁻¹^(2*k+2)*a^(2*k+2)))*
          (x^(2*k+2)*Real.exp (-(2/Real.pi^2)*(a*x)^2)):=by rw [hc,mul_one]
      _=_:=by ring
  simp only [heq,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_mul_left (originalNoiseGaussian944 k) ha.ne',mul_zero,smul_eq_mul]
  have hbound:(∫ x in (0:ℝ)..(a*Real.pi),originalNoiseGaussian944 k x)≤
      ∫ x,originalNoiseGaussian944 k x ∂volume:=by
    rw [intervalIntegral.integral_of_le (by positivity)]
    exact integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall (originalNoiseGaussianNonneg944 k))
      (originalNoiseGaussianIntegrable944 k)
  calc
    _≤((1/2:ℝ)^k*a⁻¹^(2*k+2))*(a⁻¹*(∫ x,originalNoiseGaussian944 k x ∂volume)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr ha.le)) (by positivity)
    _=_:=by rw [show 2*k+3=2*k+2+1 by omega,pow_succ];ring

#print axioms originalNoiseGaussianIntegrable944
#print axioms originalNoiseGaussianNonneg944
#print axioms originalCompactNoiseMUpper944
end
end XuGap
