import XuGap.OriginalCompactNoiseNormalizedMoment944

namespace XuGap
open MeasureTheory Set
noncomputable section

def originalNoiseComplexNumerator944 (y b:ℝ):ℂ:=
  ∫ x in (0:ℝ)..Real.pi,
    originalCompactNoisePhase944 originalCompactNoisePrice944 b x*
      ((originalCompactNoiseRadial944 y x:ℝ):ℂ)

def originalNoiseComplexRatio944 (y b:ℝ):ℂ:=
  originalNoiseComplexNumerator944 y b / (originalCompactNoiseZ944 y:ℂ)

theorem originalNoiseComplexNumeratorRe944 (y b:ℝ):
    (originalNoiseComplexNumerator944 y b).re=
      ∫ x in (0:ℝ)..Real.pi,
        Real.cos (b*originalCompactNoisePrice944 x)*originalCompactNoiseRadial944 y x:=by
  let f:=fun x:ℝ=>originalCompactNoisePhase944 originalCompactNoisePrice944 b x*
    ((originalCompactNoiseRadial944 y x:ℝ):ℂ)
  have hf:Continuous f:=by
    unfold f originalCompactNoisePhase944 originalCompactNoiseRadial944 originalCompactNoisePrice944
    fun_prop
  unfold originalNoiseComplexNumerator944
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,intervalIntegral.integral_of_le Real.pi_pos.le]
  change RCLike.re (∫ x in Ioc (0:ℝ) Real.pi,f x) = _
  have hi:Integrable f (volume.restrict (Ioc (0:ℝ) Real.pi)):=
    (hf.intervalIntegrable (μ:=volume) 0 Real.pi).1
  rw [←integral_re hi]
  apply integral_congr_ae
  filter_upwards [] with x
  change (f x).re=_
  unfold f
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,originalCompactNoisePhaseRe944]

theorem originalNoiseComplexReBound944 (y b:ℝ) (hy:1≤y):
    1-(b^2/2)*(originalNoiseMomentConstant944 2/y^2)≤(originalNoiseComplexRatio944 y b).re:=by
  obtain ⟨hz,hm⟩:=originalCompactNoiseNormalizedMoment944 y hy 2
  let f:=fun x:ℝ=>Real.cos (b*originalCompactNoisePrice944 x)*originalCompactNoiseRadial944 y x
  let g:=fun x:ℝ=>(1-(b^2/2)*(originalCompactNoisePrice944 x)^2)*originalCompactNoiseRadial944 y x
  have hf:Continuous f:=by
    unfold f originalCompactNoiseRadial944 originalCompactNoisePrice944
    fun_prop
  have hg:Continuous g:=by
    unfold g originalCompactNoiseRadial944 originalCompactNoisePrice944
    fun_prop
  have hl:∀ x∈Icc (0:ℝ) Real.pi,g x≤f x:=by
    intro x _
    unfold g f
    refine mul_le_mul_of_nonneg_right ?_ (by unfold originalCompactNoiseRadial944; positivity)
    convert Real.one_sub_sq_div_two_le_cos (x:=b*originalCompactNoisePrice944 x) using 1
    ring
  have hi:=intervalIntegral.integral_mono_on Real.pi_pos.le
    (hg.intervalIntegrable (μ:=volume) 0 Real.pi) (hf.intervalIntegrable (μ:=volume) 0 Real.pi) hl
  have hG: (∫ x in (0:ℝ)..Real.pi,g x)=
      originalCompactNoiseZ944 y-(b^2/2)*originalCompactNoiseM944 y 2:=by
    have h₁:=originalCompactNoiseRadialContinuous944 y
    have h₂:Continuous (fun x:ℝ=>(b^2/2)*((originalCompactNoisePrice944 x)^2*originalCompactNoiseRadial944 y x)):=by
      unfold originalCompactNoiseRadial944 originalCompactNoisePrice944
      fun_prop
    unfold g
    simp only [sub_mul,one_mul,mul_assoc]
    rw [intervalIntegral.integral_sub (h₁.intervalIntegrable (μ:=volume) 0 Real.pi)
      (h₂.intervalIntegrable (μ:=volume) 0 Real.pi),intervalIntegral.integral_const_mul]
    rfl
  rw [hG] at hi
  unfold originalNoiseComplexRatio944
  rw [Complex.div_ofReal_re,originalNoiseComplexNumeratorRe944]
  apply (le_div_iff₀ hz).mpr
  have hh:=mul_le_mul_of_nonneg_left ((div_le_iff₀ hz).mp hm) (by positivity:0≤b^2/2)
  change originalCompactNoiseZ944 y-(b^2/2)*originalCompactNoiseM944 y 2≤_ at hi
  nlinarith only [hi,hh]

theorem originalNoiseComplexStrip944 (y b:ℝ) (hy:1≤y)
    (hsmall:(b^2/2)*(originalNoiseMomentConstant944 2/y^2)≤1/2):
    originalNoiseComplexRatio944 y b≠0 ∧
      ‖originalNoiseComplexRatio944 y b‖⁻¹≤
        Real.exp (b^2*(originalNoiseMomentConstant944 2/y^2)):=by
  have hn:0≤(b^2/2)*(originalNoiseMomentConstant944 2/y^2):=
    mul_nonneg (by positivity) (div_nonneg (originalNoiseMomentConstantNonneg944 _) (sq_nonneg _))
  have hh:=originalCompactNoiseReciprocal944 _ _ hn hsmall (originalNoiseComplexReBound944 y b hy)
  convert hh using 2; ring

#print axioms originalNoiseComplexNumeratorRe944
#print axioms originalNoiseComplexReBound944
#print axioms originalNoiseComplexStrip944
end
end XuGap
