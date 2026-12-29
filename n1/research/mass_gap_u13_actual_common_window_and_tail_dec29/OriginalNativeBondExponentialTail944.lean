import XuGap.OriginalNativeBondCovariance944
import XuGap.OriginalCompactNoiseNormalizedMoment944

/-! One actual native real compact normalized bond tail; no interacting
conditional law or multiple-link independence. -/
namespace XuGap
open Matrix MeasureTheory Set
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
noncomputable section
set_option maxHeartbeats 1800000

theorem originalNativeBondRawTailPoint944 (y h:ℝ) (hy:0≤y) (u:SU2)
    (hu:h≤originalNativeBondPrice944 u):
    originalNativeBondRaw944 y u≤
      Real.exp (-y*h/2)*originalNativeBondRaw944 (y/2) u := by
  unfold originalNativeBondRaw944
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hp:=mul_le_mul_of_nonneg_left hu hy
  linarith

theorem originalNativeBondRawTail944 (y h:ℝ) (hy:0≤y) :
    (∫ u in {u:SU2 | h≤originalNativeBondPrice944 u},
      originalNativeBondRaw944 y u ∂gaugeHaar) ≤
      Real.exp (-y*h/2)*originalNativeBondZ944 (y/2) := by
  let S: Set SU2 := {u | h≤originalNativeBondPrice944 u}
  have hi:Integrable (originalNativeBondRaw944 y) gaugeHaar:=
    (originalNativeBondRawContinuous944 y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj:Integrable (originalNativeBondRaw944 (y/2)) gaugeHaar:=
    (originalNativeBondRawContinuous944 (y/2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm:MeasurableSet S := measurableSet_le measurable_const originalNativeBondPriceContinuous944.measurable
  have hpt:∀ u∈S,originalNativeBondRaw944 y u≤
      Real.exp (-y*h/2)*originalNativeBondRaw944 (y/2) u :=
    fun u hu=>originalNativeBondRawTailPoint944 y h hy u hu
  calc
    _≤∫ u in S,Real.exp (-y*h/2)*originalNativeBondRaw944 (y/2) u ∂gaugeHaar:=
      setIntegral_mono_on hi.integrableOn (hj.const_mul _).integrableOn hm hpt
    _≤∫ u:SU2,Real.exp (-y*h/2)*originalNativeBondRaw944 (y/2) u ∂gaugeHaar:=
      integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall (fun u=>mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
        (hj.const_mul _)
    _=_:=by rw [integral_const_mul];rfl

theorem originalNativeBondNormalizedTail944 (y h:ℝ) (hy:0≤y) :
    (∫ u in {u:SU2 | h≤originalNativeBondPrice944 u},
      originalNativeBondDensity944 y 1 u ∂gaugeHaar) ≤
      Real.exp (-y*h/2)*(originalNativeBondZ944 (y/2)/originalNativeBondZ944 y) := by
  unfold originalNativeBondDensity944
  simp only [inv_one,mul_one]
  rw [integral_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (originalNativeBondRawTail944 y h hy)
    (originalNativeBondZPositive944 y hy).le

theorem originalCompactNoiseZUpper944 (y:ℝ) (hy:0<y) :
    originalCompactNoiseZ944 y≤
      (Real.sqrt y)⁻¹^3*(∫ x,originalNoiseGaussian944 0 x ∂volume) := by
  have h:=originalCompactNoiseMUpper944 y hy 0
  simpa [originalCompactNoiseM944,originalCompactNoiseZ944] using h

theorem originalNativeBondPredictorTail944 (y h:ℝ) (hy:0≤y) (q:SU2) :
    (∫ u in {u:SU2 | h≤originalNativeBondPrice944 (u*q⁻¹)},
      originalNativeBondDensity944 y q u ∂gaugeHaar) ≤
      Real.exp (-y*h/2)*(originalNativeBondZ944 (y/2)/originalNativeBondZ944 y) := by
  let S: Set SU2 := {u | h≤originalNativeBondPrice944 (u*q⁻¹)}
  have hc : ∀ z:ℝ, Continuous (fun u:SU2=>originalNativeBondDensity944 z q u) := by
    intro z
    exact ((originalNativeBondRawContinuous944 z).comp (continuous_id.mul continuous_const)).div_const _
  have hi:Integrable (originalNativeBondDensity944 y q) gaugeHaar:=
    (hc y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj:Integrable (originalNativeBondDensity944 (y/2) q) gaugeHaar:=
    (hc (y/2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let K:=Real.exp (-y*h/2)*(originalNativeBondZ944 (y/2)/originalNativeBondZ944 y)
  have hK:0≤K:=by
    unfold K
    exact mul_nonneg (Real.exp_nonneg _) (div_nonneg (originalNativeBondZPositive944 (y/2) (by positivity)).le (originalNativeBondZPositive944 y hy).le)
  have hm:MeasurableSet S := measurableSet_le measurable_const
    (originalNativeBondPriceContinuous944.measurable.comp (measurable_mul_const q⁻¹))
  have hpt:∀ u∈S,originalNativeBondDensity944 y q u≤
      K*originalNativeBondDensity944 (y/2) q u := by
    intro u hu
    unfold originalNativeBondDensity944 K
    have hpos:=originalNativeBondZPositive944 y hy
    have hp2:=originalNativeBondZPositive944 (y/2) (by positivity)
    calc
      _≤(Real.exp (-y*h/2)*originalNativeBondRaw944 (y/2) (u*q⁻¹))/originalNativeBondZ944 y :=
        div_le_div_of_nonneg_right (originalNativeBondRawTailPoint944 y h hy (u*q⁻¹) hu) hpos.le
      _=_:=by field_simp [hp2.ne',hpos.ne'];ring
  calc
    _≤∫ u in S,K*originalNativeBondDensity944 (y/2) q u ∂gaugeHaar:=
      setIntegral_mono_on hi.integrableOn (hj.const_mul _).integrableOn hm hpt
    _≤∫ u:SU2,K*originalNativeBondDensity944 (y/2) q u ∂gaugeHaar:=
      integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall (fun u=>mul_nonneg hK (originalNativeBondDensityPositive944 (y/2) (by positivity) q u).le))
        (hj.const_mul _)
    _=_:=by rw [integral_const_mul,originalNativeBondUnit944 (y/2) (by positivity) q,mul_one]

theorem originalCompactNoiseZHalfRatio944 (y:ℝ) (hy:2≤y) :
    originalCompactNoiseZ944 (y/2)/originalCompactNoiseZ944 y ≤
      (Real.sqrt 2)^3 * originalNoiseMomentConstant944 0 := by
  have hy1:1≤y:=by linarith
  have hy0:0<y:=by linarith
  have hz:0<originalCompactNoiseZ944 y:=(originalCompactNoiseNormalizedMoment944 y hy1 0).1
  have hupper:=originalCompactNoiseZUpper944 (y/2) (by positivity)
  have hlower:originalNoiseZConstant944*(Real.sqrt y)⁻¹^3≤originalCompactNoiseZ944 y:=by
    unfold originalNoiseZConstant944
    convert originalCompactNoiseZLower944 y hy1 using 1;ring
  have hs:0<Real.sqrt y:=Real.sqrt_pos.2 hy0
  have h2:0<Real.sqrt 2:=by positivity
  apply (div_le_iff₀ hz).mpr
  refine hupper.trans ?_
  calc
    _=(Real.sqrt 2)^3*originalNoiseMomentConstant944 0*
        (originalNoiseZConstant944*(Real.sqrt y)⁻¹^3):=by
      rw [Real.sqrt_div hy0.le]
      unfold originalNoiseMomentConstant944
      simp only [pow_zero,one_mul]
      field_simp [hs.ne',h2.ne',originalNoiseZConstantPositive944.ne']
    _≤_:=mul_le_mul_of_nonneg_left hlower (mul_nonneg (pow_nonneg h2.le _) (originalNoiseMomentConstantNonneg944 0))

#print axioms originalNativeBondRawTailPoint944
#print axioms originalNativeBondRawTail944
#print axioms originalNativeBondNormalizedTail944
#print axioms originalCompactNoiseZUpper944
#print axioms originalNativeBondPredictorTail944
#print axioms originalCompactNoiseZHalfRatio944
end
end XuGap
