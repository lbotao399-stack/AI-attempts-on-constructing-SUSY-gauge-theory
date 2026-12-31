import XuGap.ActualProfileMeasure

noncomputable section

open MeasureTheory Filter Topology

open scoped InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (T : JointSpectrum H)

theorem actualProfileMeasure_realQuadratic (h : Momentum → ℝ) (hp : ∀ x, 0 ≤ h x)
    (hc : Continuous h) (hi : Integrable h) (τ r : ℝ) (A : H →L[ℂ] H) (v : H) :
    (actualSpatialQuadratic T A (actualProfileMeasure h τ r) v).re =
      ∫ x, h x * (actualSpatialMatrix T A v (splitPosition (r • shellShift τ x))).re := by
  rw [actualProfileMeasure_quadratic T h hp hc τ r A v]
  have hI : Integrable (fun x => (h x:ℂ)*actualSpatialMatrix T A v (splitPosition (r • shellShift τ x))) := by
    have hcont : Continuous (fun x => T.U (-splitPosition (r • shellShift τ x)) v) :=
      (T.U_strong v).comp ((splitPosition_continuous.comp ((shellShift_cont τ).const_smul r)).neg)
    apply (hi.mul_const (‖A‖*‖v‖^2)).mono'
    · exact ((Complex.continuous_ofReal.comp hc).mul (hcont.inner (A.continuous.comp hcont))).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hp x)]
      exact mul_le_mul_of_nonneg_left (actualSpatialMatrix_bound T A v _) (hp x)
  change Complex.reCLM (∫ x, (h x:ℂ)*actualSpatialMatrix T A v (splitPosition (r • shellShift τ x))) = _
  rw [← Complex.reCLM.integral_comp_comm hI]
  apply integral_congr_ae
  filter_upwards with x
  simp [Complex.mul_re]

end XuGap
