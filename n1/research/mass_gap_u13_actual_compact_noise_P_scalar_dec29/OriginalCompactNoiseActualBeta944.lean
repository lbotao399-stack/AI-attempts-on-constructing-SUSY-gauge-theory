import XuGap.OriginalCompactNoiseComplexRatio944

namespace XuGap
open MeasureTheory Set
noncomputable section

def originalNoiseBetaPartition944 (β:ℂ) (κ:ℝ):ℂ:=
  ∫ x in (0:ℝ)..Real.pi, Complex.exp (-(κ:ℂ)*β*(originalCompactNoisePrice944 x:ℂ))*
    ((Real.sin x)^2:ℝ)

theorem originalNoiseBetaPartitionIdentity944 (β:ℂ) (κ:ℝ):
    originalNoiseBetaPartition944 β κ =
      originalNoiseComplexNumerator944 (κ*β.re) (-κ*β.im):=by
  unfold originalNoiseBetaPartition944 originalNoiseComplexNumerator944
  apply intervalIntegral.integral_congr
  intro x _
  unfold originalCompactNoisePhase944 originalCompactNoiseRadial944
  push_cast
  rw [←mul_assoc,←Complex.exp_add]
  congr 2
  nth_rw 1 [←Complex.re_add_im β]
  ring

theorem originalNoiseBetaStrip944 (β:ℂ) (κ:ℝ) (hκ:0<κ) (hY:1≤κ*β.re)
    (hsmall:((-κ*β.im)^2/2)*(originalNoiseMomentConstant944 2/(κ*β.re)^2)≤1/2):
    originalNoiseBetaPartition944 β κ≠0 ∧
      (‖originalNoiseBetaPartition944 β κ‖/originalCompactNoiseZ944 (κ*β.re))⁻¹≤
        Real.exp ((β.im/β.re)^2*originalNoiseMomentConstant944 2):=by
  have hy:0<κ*β.re:=by linarith
  have ha:0<β.re:=pos_of_mul_pos_right hy hκ.le
  have hz:0<originalCompactNoiseZ944 (κ*β.re):=
    (originalCompactNoiseNormalizedMoment944 (κ*β.re) hY 2).1
  obtain ⟨hn,hh⟩:=originalNoiseComplexStrip944 (κ*β.re) (-κ*β.im) hY hsmall
  unfold originalNoiseComplexRatio944 at hn hh
  rw [←originalNoiseBetaPartitionIdentity944] at hn hh
  refine ⟨fun h=>hn (by simp [h]),?_⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz.le] at hh
  convert hh using 2
  field_simp [ha.ne',hκ.ne']
  ring

#print axioms originalNoiseBetaPartitionIdentity944
#print axioms originalNoiseBetaStrip944
end
end XuGap
