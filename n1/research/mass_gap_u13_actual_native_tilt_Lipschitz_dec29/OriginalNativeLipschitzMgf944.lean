import XuGap.OriginalNativeSquareCosh944
import XuGap.OriginalNativeNoiseSymmetrize944

namespace XuGap
noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
set_option maxHeartbeats 1500000

theorem originalNativeLipschitzMgf944 (y t L:ℝ) (hy:2≤y) (hL:0<L)
    (f:SU2→ℝ) (hf:Continuous f)
    (hLip:∀ u v,(f u-f v)^2≤L^2*originalNativeBondPrice944 (u*v⁻¹))
    (hrad:∀ z:ℝ,originalNativeBondZ944 z=(2/Real.pi)*originalCompactNoiseZ944 z):
    (∫ u,Real.exp (t*(f u-(∫ v,f v ∂originalNativeNoiseMeasure944 y))) ∂originalNativeNoiseMeasure944 y)≤
      Real.exp (2*originalNearbyConstant944^2*L^2*t^2/y):=by
  let μ:=originalNativeNoiseMeasure944 y
  have hy0:0≤y:=by linarith
  letI:IsProbabilityMeasure μ:=originalNativeNoiseProbability944 y hy0
  let ν:=y/(4*L^2)
  have hν:0<ν:=by positivity
  let g:=fun z:SU2×SU2=>f z.1-f z.2
  have hg:Continuous g:=(hf.comp continuous_fst).sub (hf.comp continuous_snd)
  have hs: (∫ z,Real.exp (ν*(g z)^2) ∂(μ.prod μ))≤originalNearbyConstant944^2:=
    originalNativeLipschitzSquare944 y L hy hL f hf hLip hrad
  have hgi:Integrable (fun z=>Real.exp (ν*(g z)^2)) (μ.prod μ):=
    (Real.continuous_exp.comp (continuous_const.mul (hg.pow _))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hM:1≤originalNearbyConstant944^2:=by
    have h:=integral_mono (integrable_const (1:ℝ)) hgi (fun z=>Real.one_le_exp_iff.mpr (by positivity :0≤ν*(g z)^2))
    exact (by simpa using h : 1≤∫ z,Real.exp (ν*(g z)^2) ∂(μ.prod μ)).trans hs
  have he:=originalSquareCoshMgf944 (μ.prod μ) ν t (originalNearbyConstant944^2) hν hM g hg hs
  refine (originalNativeNoiseSymmetrize944 y t hy0 f hf).trans (he.trans_eq ?_)
  congr 1
  unfold ν
  field_simp [hL.ne',show y≠0 by linarith]
  ring

/-- Same held predictor q. Chord-Lipschitz f may be any actual local
function of the full raw SU2 draw, not a scalar log component. -/
theorem originalNativeLipschitzPredictorMgf944 (y t L:ℝ) (hy:2≤y) (hL:0<L)
    (q:SU2) (f:SU2→ℝ) (hf:Continuous f)
    (hLip:∀ u v,(f u-f v)^2≤L^2*originalNativeBondPrice944 (u*v⁻¹))
    (hrad:∀ z:ℝ,originalNativeBondZ944 z=(2/Real.pi)*originalCompactNoiseZ944 z):
    (∫ u,Real.exp (t*(f u-(∫ v,f v*originalNativeBondDensity944 y q v ∂gaugeHaar)))*
      originalNativeBondDensity944 y q u ∂gaugeHaar)≤
      Real.exp (2*originalNearbyConstant944^2*L^2*t^2/y):=by
  have hy0:0≤y:=by linarith
  let g:=fun u:SU2=>f (u*q)
  have hg:Continuous g:=hf.comp (continuous_id.mul continuous_const)
  have hG(u v:SU2):(g u-g v)^2≤L^2*originalNativeBondPrice944 (u*v⁻¹):=by
    unfold g
    have h:=hLip (u*q) (v*q)
    rw [show u*q*(v*q)⁻¹=u*v⁻¹ by group] at h
    exact h
  have e:=originalNativeLipschitzMgf944 y t L hy hL g hg hG hrad
  rw [originalNativeNoiseRead944 y hy0,originalNativeNoiseRead944 y hy0] at e
  letI:=originalNativeHaarRight944
  have hm:(∫ v,f v*originalNativeBondDensity944 y q v ∂gaugeHaar)=
      ∫ v,g v*originalNativeBondDensity944 y 1 v ∂gaugeHaar:=by
    let h:=fun v:SU2=>g v*originalNativeBondDensity944 y 1 v
    have hpt(v:SU2):f v*originalNativeBondDensity944 y q v=h (v*q⁻¹):=by
      unfold h g originalNativeBondDensity944
      simp [mul_assoc]
    simp_rw [hpt]
    exact integral_mul_right_eq_self h q⁻¹
  rw [hm]
  let h:=fun v:SU2=>Real.exp (t*(g v-(∫ w,g w*originalNativeBondDensity944 y 1 w ∂gaugeHaar)))*
      originalNativeBondDensity944 y 1 v
  have hpt(v:SU2):Real.exp (t*(f v-(∫ w,g w*originalNativeBondDensity944 y 1 w ∂gaugeHaar)))*
      originalNativeBondDensity944 y q v=h (v*q⁻¹):=by
    unfold h g originalNativeBondDensity944
    simp [mul_assoc]
  simp_rw [hpt]
  rw [integral_mul_right_eq_self]
  exact e

#print axioms originalNativeLipschitzMgf944
#print axioms originalNativeLipschitzPredictorMgf944
end
end XuGap
