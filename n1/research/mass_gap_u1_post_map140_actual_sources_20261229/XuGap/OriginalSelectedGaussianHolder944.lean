import XuGap.OriginalSelectedGaussianVectorTail944
import XuGap.OriginalSelectedRatioFourth944
import XuGap.OriginalSelectedGaussianScoreMoment944
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Actual November (12.5): the ratio, rare event and kernel score
are read against the one conditional selected Gaussian. This is
not a product of independent event and ratio expectations. -/
namespace XuGap
open Matrix MeasureTheory Set
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {Ω:Type} [MeasurableSpace Ω]
theorem originalJointComponentHolder944
    (μ:Measure Ω) (E:Set Ω) (hE:MeasurableSet E)
    (r d:Ω→ℝ≥0∞) (hr:Measurable r) (hd:Measurable d) :
    (∫⁻ z,r z*d z*(E.indicator (fun _=>1) z) ∂μ) ≤
      (∫⁻ z,(r z)^4 ∂μ)^(1/4:ℝ)*(μ E)^(1/4:ℝ)*(∫⁻ z,(d z)^2 ∂μ)^(1/2:ℝ) := by
  let I:Ω→ℝ≥0∞ := E.indicator (fun _=>1)
  have hI:Measurable I:=measurable_const.indicator hE
  have hI2:∀ z,I z^2=I z:=by
    intro z
    by_cases h:z∈E <;> simp [I,h]
  have hm:Measurable (fun z=>r z^2):=by fun_prop
  have h1:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hm.aemeasurable hI.aemeasurable
  simp only [Pi.mul_apply,ENNReal.rpow_two,←pow_mul] at h1
  norm_num at h1
  simp_rw [hI2] at h1
  have hIe:(∫⁻ z,I z ∂μ)=μ E:=lintegral_indicator_one hE
  rw [hIe] at h1
  have h2p:Measurable (fun z=>r z*I z):=hr.mul hI
  have h2:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two h2p.aemeasurable hd.aemeasurable
  simp only [Pi.mul_apply,ENNReal.rpow_two,mul_pow] at h2
  simp_rw [hI2] at h2
  have hR:=ENNReal.rpow_le_rpow h1 (show 0≤(1/2:ℝ) by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,←ENNReal.rpow_mul] at hR
  norm_num at hR h2
  calc
    _=∫⁻ z,(r z*I z)*d z ∂μ:=lintegral_congr fun z=>by dsimp [I]; ac_rfl
    _≤(∫⁻ z,r z^2*I z ∂μ)^(1/2:ℝ)*(∫⁻ z,d z^2 ∂μ)^(1/2:ℝ):=h2
    _≤_:=mul_le_mul_right' hR _

#print axioms originalJointComponentHolder944
end
end XuGap
