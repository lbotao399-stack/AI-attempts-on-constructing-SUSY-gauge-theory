import XuGap.ActualProfileMeasure
import XuGap.ActualBroadWeight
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
      (T.U_strong v).comp ((splitPosition_continuous.comp (continuous_const.smul (shellShift_cont τ))).neg)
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

def actualNormalizedProfile (h : Momentum → ℝ) (x : Momentum) : ℝ := h x/(∫ y,h y)
theorem actualProfileMeasure_mass (h : Momentum → ℝ) (hp : ∀ x, 0 ≤ h x)
    (hc : Continuous h) (hi : Integrable h) (hm : 0 < ∫ x,h x)
    (τ r : ℝ) : IsProbabilityMeasure (actualProfileMeasure (actualNormalizedProfile h) τ r) :=
  actualProfileMeasure_prob (actualNormalizedProfile h) (fun x => div_nonneg (hp x) hm.le) (hc.div_const _)
    (hi.div_const _) (by change (∫ x,h x/(∫ y,h y))=1; rw [integral_div,div_self hm.ne']) τ r

theorem actualProfileMeasure_unscaled (h : Momentum → ℝ) (hp : ∀ x, 0 ≤ h x)
    (hc : Continuous h) (hi : Integrable h) (hm : 0 < ∫ x,h x)
    (τ r : ℝ) (A : H →L[ℂ] H) (v : H) :
    (∫ x, h x*(actualSpatialMatrix T A v (splitPosition (r • shellShift τ x))).re) =
      (∫ x,h x)*(actualSpatialQuadratic T A (actualProfileMeasure (actualNormalizedProfile h) τ r) v).re := by
  rw [actualProfileMeasure_realQuadratic T (actualNormalizedProfile h) (fun x => div_nonneg (hp x) hm.le) (hc.div_const _)
    (hi.div_const _) τ r A v,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold actualNormalizedProfile
  field_simp [hm.ne']
#print axioms XuGap.actualProfileMeasure_realQuadratic
#print axioms XuGap.actualProfileMeasure_mass
#print axioms XuGap.actualProfileMeasure_unscaled
end XuGap
