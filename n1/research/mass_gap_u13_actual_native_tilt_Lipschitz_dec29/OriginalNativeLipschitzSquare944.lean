import XuGap.OriginalNativeNoiseProbability944
import Mathlib.MeasureTheory.Integral.Prod
namespace XuGap
noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
set_option maxHeartbeats 1500000

theorem originalNativeLipschitzSquare944 (y L:ℝ) (hy:2≤y) (hL:0<L)
    (f:SU2→ℝ) (hf:Continuous f)
    (hLip:∀ u v,(f u-f v)^2≤L^2*originalNativeBondPrice944 (u*v⁻¹))
    (hrad:∀ z:ℝ,originalNativeBondZ944 z=(2/Real.pi)*originalCompactNoiseZ944 z):
    (∫ z:SU2×SU2,Real.exp ((y/(4*L^2))*(f z.1-f z.2)^2)
        ∂((originalNativeNoiseMeasure944 y).prod (originalNativeNoiseMeasure944 y)))≤
      originalNearbyConstant944^2:=by
  let μ:=originalNativeNoiseMeasure944 y
  letI:IsProbabilityMeasure μ:=originalNativeNoiseProbability944 y (by linarith)
  let w:=fun u:SU2=>Real.exp ((y/2)*originalNativeBondPrice944 u)
  have hw:Continuous w:=Real.continuous_exp.comp (continuous_const.mul originalNativeBondPriceContinuous944)
  have hwInt:Integrable w μ:=hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA:Continuous (fun z:SU2×SU2=>Real.exp ((y/(4*L^2))*(f z.1-f z.2)^2)):=
    Real.continuous_exp.comp (continuous_const.mul (((hf.comp continuous_fst).sub (hf.comp continuous_snd)).pow _))
  have hAi:Integrable (fun z:SU2×SU2=>Real.exp ((y/(4*L^2))*(f z.1-f z.2)^2)) (μ.prod μ):=
    hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hBi:Integrable (fun z:SU2×SU2=>w z.1*w z.2) (μ.prod μ):=
    ((hw.comp continuous_fst).mul (hw.comp continuous_snd)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h(u v:SU2):Real.exp ((y/(4*L^2))*(f u-f v)^2)≤w u*w v:=by
    unfold w
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e:=originalNativeChordTriangle944 u v 1
    rw [inv_one,mul_one,one_mul,originalNativeBondPriceInv944] at e
    have h0:(f u-f v)^2≤L^2*(2*originalNativeBondPrice944 u+2*originalNativeBondPrice944 v):=
      (hLip u v).trans (mul_le_mul_of_nonneg_left e (sq_nonneg _))
    have h1:=mul_le_mul_of_nonneg_left h0 (by positivity:y/(4*L^2)≥0)
    calc
      _≤y/(4*L^2)*(L^2*(2*originalNativeBondPrice944 u+2*originalNativeBondPrice944 v)):=h1
      _=_:=by field_simp [hL.ne'];ring
  change (∫ z:SU2×SU2,Real.exp ((y/(4*L^2))*(f z.1-f z.2)^2) ∂(μ.prod μ))≤_
  refine (integral_mono hAi hBi (fun z=>h z.1 z.2)).trans ?_
  rw [integral_prod_mul]
  have h0:0≤∫ u,w u ∂μ:=integral_nonneg (fun _=>Real.exp_nonneg _)
  have hbound:(∫ u,w u ∂μ)≤originalNearbyConstant944:=originalNativeNoiseHalfTilt944 y hy hrad
  exact (mul_le_mul hbound hbound h0 (h0.trans hbound)).trans_eq (by ring)

#print axioms originalNativeLipschitzSquare944
end
end XuGap
