import XuGap.OriginalNativeCommonLiftHaar944
import XuGap.OriginalCompactNoiseActualBeta944

/-! Actual original complex-beta compact link law on the native
real SU2 contour. The original radial pushforward geometry is
explicit at this receiver. No contour deformation, or positivity
of the complex measure. -/
namespace XuGap
open Matrix MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
noncomputable section

def originalNativeComplexRaw944 (β:ℂ) (κ:ℝ) (u:SU2):ℂ :=
  Complex.exp (-(κ:ℂ)*β*(originalNativeBondPrice944 u:ℂ))

def originalNativeComplexZ944 (β:ℂ) (κ:ℝ):ℂ :=
  ∫ u:SU2,originalNativeComplexRaw944 β κ u ∂gaugeHaar

def originalNativeComplexDensity944 (β:ℂ) (κ:ℝ) (q u:SU2):ℂ :=
  originalNativeComplexRaw944 β κ (u*q⁻¹)/originalNativeComplexZ944 β κ

theorem originalNativeComplexRawContinuous944 (β:ℂ) (κ:ℝ):
    Continuous (originalNativeComplexRaw944 β κ):=by
  unfold originalNativeComplexRaw944
  exact Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp originalNativeBondPriceContinuous944))

theorem originalNativeComplexUnit944 (β:ℂ) (κ:ℝ) (q:SU2)
    (hz:originalNativeComplexZ944 β κ ≠0) :
    (∫ u:SU2,originalNativeComplexDensity944 β κ q u ∂gaugeHaar)=1 := by
  unfold originalNativeComplexDensity944
  rw [integral_div]
  have hMP:MeasurePreserving (fun u:SU2=>u*q⁻¹) gaugeHaar gaugeHaar:=by
    letI:=originalNativeRightHaar944
    exact measurePreserving_mul_right gaugeHaar q⁻¹
  rw [hMP.integral_comp ((Homeomorph.mulRight q⁻¹).toMeasurableEquiv.measurableEmbedding)
      (originalNativeComplexRaw944 β κ)]
  exact div_self hz

theorem originalNativeComplexAbsRaw944 (β:ℂ) (κ:ℝ) (u:SU2):
    ‖originalNativeComplexRaw944 β κ u‖ =
      originalNativeBondRaw944 (κ*β.re) u := by
  unfold originalNativeComplexRaw944 originalNativeBondRaw944
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

theorem originalNativeComplexAbsMass944 (β:ℂ) (κ:ℝ) (q:SU2) :
    (∫ u:SU2,‖originalNativeComplexDensity944 β κ q u‖ ∂gaugeHaar) =
      originalNativeBondZ944 (κ*β.re)/‖originalNativeComplexZ944 β κ‖ := by
  unfold originalNativeComplexDensity944
  simp_rw [norm_div,originalNativeComplexAbsRaw944]
  rw [integral_div]
  letI:=originalNativeRightHaar944
  rw [integral_mul_right_eq_self]
  rfl

theorem originalNativeComplexStrip944 (β:ℂ) (κ:ℝ) (hκ:0<κ) (hY:1≤κ*β.re)
    (hsmall:((-κ*β.im)^2/2)*(originalNoiseMomentConstant944 2/(κ*β.re)^2)≤1/2)
    (hRadC:originalNativeComplexZ944 β κ=(2/Real.pi:ℝ) • originalNoiseBetaPartition944 β κ)
    (hRadR:originalNativeBondZ944 (κ*β.re)=(2/Real.pi)*originalCompactNoiseZ944 (κ*β.re)) :
    originalNativeComplexZ944 β κ≠0 ∧
      ∀ q:SU2,(∫ u:SU2,‖originalNativeComplexDensity944 β κ q u‖ ∂gaugeHaar)≤
        Real.exp ((β.im/β.re)^2*originalNoiseMomentConstant944 2) := by
  obtain ⟨hZ,hB⟩:=originalNoiseBetaStrip944 β κ hκ hY hsmall
  have hpi:0<(2/Real.pi:ℝ):=by positivity
  have hR:0<originalCompactNoiseZ944 (κ*β.re):=
    (originalCompactNoiseNormalizedMoment944 (κ*β.re) hY 0).1
  refine ⟨?_,?_⟩
  · rw [hRadC]
    exact smul_ne_zero hpi.ne' hZ
  · intro q
    rw [originalNativeComplexAbsMass944 β κ q,hRadR,hRadC,norm_smul,Real.norm_eq_abs,abs_of_pos hpi,mul_div_mul_left _ _ hpi.ne']
    rwa [inv_div] at hB

#print axioms originalNativeComplexRawContinuous944
#print axioms originalNativeComplexUnit944
#print axioms originalNativeComplexAbsRaw944
#print axioms originalNativeComplexAbsMass944
#print axioms originalNativeComplexStrip944
end
end XuGap
