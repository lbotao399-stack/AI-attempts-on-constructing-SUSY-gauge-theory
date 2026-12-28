import XuGap.ActualSpatialQuadratic
import XuGap.ShellDerivative
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace
namespace XuGap
def actualProfileMeasure (h : Momentum → ℝ) (τ r : ℝ) : Measure FourMomentum :=
  Measure.map (fun x => splitPosition (r • shellShift τ x))
    (volume.withDensity (fun x => ENNReal.ofReal (h x)))
theorem actualProfileMeasure_prob (h : Momentum → ℝ) (hp : ∀ x, 0 ≤ h x)
    (_hc : Continuous h) (hi : Integrable h) (hm : (∫ x,h x)=1) (τ r : ℝ) :
    IsProbabilityMeasure (actualProfileMeasure h τ r) := by
  constructor
  unfold actualProfileMeasure
  have hmap : Measurable (fun x : Momentum => splitPosition (r • shellShift τ x)) :=
    (splitPosition_continuous.comp (continuous_const.smul (shellShift_cont τ))).measurable
  rw [Measure.map_apply hmap MeasurableSet.univ,Set.preimage_univ,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ,← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp),hm,ENNReal.ofReal_one]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)
omit [CompleteSpace H] in
theorem actualProfileMeasure_quadratic (h : Momentum → ℝ) (hp : ∀ x, 0 ≤ h x)
    (hc : Continuous h) (τ r : ℝ) (A : H →L[ℂ] H) (v : H) :
    actualSpatialQuadratic T A (actualProfileMeasure h τ r) v =
      ∫ x, (h x:ℂ) * actualSpatialMatrix T A v (splitPosition (r • shellShift τ x)) := by
  unfold actualSpatialQuadratic actualProfileMeasure
  have hcont : Continuous (actualSpatialMatrix T A v) := by
    have he : Continuous (fun z : FourMomentum => T.U (-z) v) := (T.U_strong v).comp continuous_neg
    exact he.inner (A.continuous.comp he)
  have hmap : Measurable (fun x : Momentum => splitPosition (r • shellShift τ x)) :=
    (splitPosition_continuous.comp (continuous_const.smul (shellShift_cont τ))).measurable
  rw [integral_map hmap.aemeasurable hcont.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by exact hc.measurable.ennreal_ofReal) (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hp x)]
  rfl
#print axioms XuGap.actualProfileMeasure_prob
#print axioms XuGap.actualProfileMeasure_quadratic
end XuGap
