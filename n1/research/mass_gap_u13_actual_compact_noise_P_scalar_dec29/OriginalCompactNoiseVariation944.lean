import XuGap.OriginalCompactNoiseActualBeta944

namespace XuGap
open MeasureTheory Set
noncomputable section

/-- The actual complex density divided by its own single compact bond
normalizer, with the identical Haar radial coordinates. The universal
factor 2/π cancels both numerator and denominator. -/
def originalNoiseBetaDensity944 (β:ℂ) (κ x:ℝ):ℂ:=
  (Complex.exp (-(κ:ℂ)*β*(originalCompactNoisePrice944 x:ℂ))*
    ((Real.sin x)^2:ℝ))/originalNoiseBetaPartition944 β κ

theorem originalNoiseBetaDensityNorm944 (β:ℂ) (κ x:ℝ):
    ‖originalNoiseBetaDensity944 β κ x‖ =
      originalCompactNoiseRadial944 (κ*β.re) x/‖originalNoiseBetaPartition944 β κ‖:=by
  unfold originalNoiseBetaDensity944 originalCompactNoiseRadial944
  rw [norm_div,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  congr 2
  simp [Complex.mul_re]

theorem originalNoiseBetaVariation944 (β:ℂ) (κ:ℝ):
    (∫ x in (0:ℝ)..Real.pi, ‖originalNoiseBetaDensity944 β κ x‖) =
      originalCompactNoiseZ944 (κ*β.re)/‖originalNoiseBetaPartition944 β κ‖:=by
  simp only [originalNoiseBetaDensityNorm944]
  rw [intervalIntegral.integral_div]
  rfl

theorem originalNoiseBetaActualStrip944 (β:ℂ) (κ:ℝ) (hκ:0<κ) (hY:1≤κ*β.re)
    (hsmall:((-κ*β.im)^2/2)*(originalNoiseMomentConstant944 2/(κ*β.re)^2)≤1/2):
    originalNoiseBetaPartition944 β κ≠0 ∧
      (∫ x in (0:ℝ)..Real.pi, ‖originalNoiseBetaDensity944 β κ x‖)≤
        Real.exp ((β.im/β.re)^2*originalNoiseMomentConstant944 2):=by
  obtain ⟨hn,hh⟩:=originalNoiseBetaStrip944 β κ hκ hY hsmall
  refine ⟨hn,?_⟩
  rw [originalNoiseBetaVariation944]
  simpa only [inv_div] using hh

#print axioms originalNoiseBetaDensityNorm944
#print axioms originalNoiseBetaVariation944
#print axioms originalNoiseBetaActualStrip944
end
end XuGap
