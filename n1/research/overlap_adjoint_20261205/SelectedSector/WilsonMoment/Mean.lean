import WilsonMoment.Ratio

/-! Bound the actual normalized single-link second chord moment. The strict inequality uses only positivity of the parameter. -/
namespace XuGap.WilsonMoment
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord chord_sq physicalUnitNorm)
open ActualNativeQuaternionChord851 (relativeTraceDot)
open ActualRepairCompactAngle851 (unitQuat unitQuat_fund quat)
open BlockNoise (weight normalizer weight_cont)
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator
variable (t : ℝ)

theorem first_moment :
    (∫ u, weight t 1 u * chord u ^ 2 ∂gaugeHaar) = -2 * slope t := by
  rw [slope,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  change weight t 1 u * chord u ^ 2 = -2 * drift t u
  have e := action u
  unfold drift
  linear_combination 2*weight t 1 u * e

theorem average (ht : 0 < t) :
    (∫ u, weight t 1 u * chord u ^ 2 / normalizer t 1 ∂gaugeHaar) < 3 / t := by
  rw [integral_div,first_moment,div_lt_div_iff₀ (BlockNoise.positive _ _) ht]
  have h := strict t ht.le
  unfold remainder at h
  linarith

end
end XuGap.WilsonMoment
#print axioms XuGap.WilsonMoment.first_moment
#print axioms XuGap.WilsonMoment.average
