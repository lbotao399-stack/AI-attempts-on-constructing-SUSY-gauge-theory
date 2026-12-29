import XuGap.OriginalNativeBondExponentialTail944

/-! Actual SU2 radial Haar pushforward supplies Z_native=(2/pi)Z_radial
from native round S^3. The conditional selected predictor tail uses it
without changing predictor or normalizer. The radial geometry source
itself is the original mathematical Haar uniqueness argument. -/
namespace XuGap
open Matrix MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
noncomputable section

theorem originalNativeBondUniformExponent944 (y h:ℝ) (hy:2≤y) (q:SU2)
    (hrad:∀ z:ℝ, originalNativeBondZ944 z=(2/Real.pi)*originalCompactNoiseZ944 z) :
    (∫ u in {u:SU2 | h≤originalNativeBondPrice944 (u*q⁻¹)},
      originalNativeBondDensity944 y q u ∂gaugeHaar) ≤
      Real.exp (-y*h/2)*((Real.sqrt 2)^3*originalNoiseMomentConstant944 0) := by
  have hy0:0≤y:=by linarith
  refine (originalNativeBondPredictorTail944 y h hy0 q).trans ?_
  rw [hrad y,hrad (y/2),mul_div_mul_left _ _ (by positivity : (2/Real.pi:ℝ)≠0)]
  exact mul_le_mul_of_nonneg_left (originalCompactNoiseZHalfRatio944 y hy) (Real.exp_nonneg _)

theorem originalNativeBondChordExponent944 (y h:ℝ) (hy:2≤y) (q:SU2)
    (hrad:∀ z:ℝ, originalNativeBondZ944 z=(2/Real.pi)*originalCompactNoiseZ944 z) :
    (∫ u in {u:SU2 | h^2/2≤originalNativeBondPrice944 (u*q⁻¹)},
      originalNativeBondDensity944 y q u ∂gaugeHaar) ≤
      Real.exp (-y*h^2/4)*((Real.sqrt 2)^3*originalNoiseMomentConstant944 0) := by
  have hbound:=originalNativeBondUniformExponent944 y (h^2/2) hy q hrad
  convert hbound using 2; ring

#print axioms originalNativeBondUniformExponent944
#print axioms originalNativeBondChordExponent944
end
end XuGap
