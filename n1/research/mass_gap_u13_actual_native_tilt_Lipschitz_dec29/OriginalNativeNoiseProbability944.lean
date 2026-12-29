import XuGap.OriginalNativeDirectionalOddCut944
import XuGap.OriginalNativeBondNearby944
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
namespace XuGap
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
set_option maxHeartbeats 1500000

def originalNativeNoiseMeasure944 (y:ℝ):Measure SU2:=
  gaugeHaar.withDensity (fun u=>ENNReal.ofReal (originalNativeBondDensity944 y 1 u))

theorem originalNativeNoiseProbability944 (y:ℝ) (hy:0≤y):
    IsProbabilityMeasure (originalNativeNoiseMeasure944 y):=by
  refine ⟨?_⟩
  unfold originalNativeNoiseMeasure944
  rw [withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [←ofReal_integral_eq_lintegral_ofReal]
  · rw [originalNativeBondUnit944 y hy 1,ENNReal.ofReal_one]
  · exact (originalNativeIdentityDensityContinuous944 y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact Filter.Eventually.of_forall fun u=>(originalNativeBondDensityPositive944 y hy 1 u).le

theorem originalNativeNoiseRead944 (y:ℝ) (hy:0≤y) (f:SU2→ℝ):
    (∫ u,f u ∂originalNativeNoiseMeasure944 y)=
      ∫ u,f u*originalNativeBondDensity944 y 1 u ∂gaugeHaar:=by
  let w:=fun u=>Real.toNNReal (originalNativeBondDensity944 y 1 u)
  have hw:Measurable w:=continuous_real_toNNReal.measurable.comp (originalNativeIdentityDensityContinuous944 y).measurable
  have he(u:SU2):(w u:ℝ≥0∞)=ENNReal.ofReal (originalNativeBondDensity944 y 1 u):=rfl
  unfold originalNativeNoiseMeasure944
  simp_rw [←he]
  rw [integral_withDensity_eq_integral_smul hw]
  apply integral_congr_ae
  filter_upwards [] with u
  change (w u:ℝ)*f u=f u*originalNativeBondDensity944 y 1 u
  rw [show (w u:ℝ)=originalNativeBondDensity944 y 1 u from Real.coe_toNNReal _ (originalNativeBondDensityPositive944 y hy 1 u).le,mul_comm]

theorem originalNativeNoiseHalfTilt944 (y:ℝ) (hy:2≤y)
    (hrad:∀ z:ℝ, originalNativeBondZ944 z=(2/Real.pi)*originalCompactNoiseZ944 z):
    (∫ u:SU2,Real.exp ((y/2)*originalNativeBondPrice944 u) ∂originalNativeNoiseMeasure944 y)≤
      originalNearbyConstant944:=by
  have hy0:0≤y:=by linarith
  rw [originalNativeNoiseRead944 y hy0]
  have e(u:SU2):Real.exp ((y/2)*originalNativeBondPrice944 u)*originalNativeBondDensity944 y 1 u=
    (originalNativeBondZ944 (y/2)/originalNativeBondZ944 y)*originalNativeBondDensity944 (y/2) 1 u:=by
    have hz:=originalNativeBondZPositive944 y hy0
    have hh:=originalNativeBondZPositive944 (y/2) (by positivity)
    unfold originalNativeBondDensity944 originalNativeBondRaw944
    simp only [inv_one,mul_one]
    rw [←mul_div_assoc,←Real.exp_add]
    rw [show y/2*originalNativeBondPrice944 u + -y*originalNativeBondPrice944 u= -(y/2)*originalNativeBondPrice944 u by ring]
    field_simp [hz.ne',hh.ne'];ring
  simp_rw [e]
  rw [integral_const_mul,originalNativeBondUnit944 (y/2) (by positivity) 1,mul_one]
  rw [hrad (y/2),hrad y,mul_div_mul_left _ _ (by positivity:(2/Real.pi:ℝ)≠0)]
  exact originalCompactNoiseZHalfRatio944 y hy

#print axioms originalNativeNoiseProbability944
#print axioms originalNativeNoiseRead944
#print axioms originalNativeNoiseHalfTilt944
end
end XuGap
