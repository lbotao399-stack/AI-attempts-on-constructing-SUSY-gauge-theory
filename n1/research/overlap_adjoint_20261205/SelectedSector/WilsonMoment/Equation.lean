import WilsonMoment.Radial

/-! Add the three transverse second derivatives at the identity. This gives the radial differential equation of the normalized-Haar partition at every positive parameter. -/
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

theorem combined (u : SU2) :
    second t 0 0 u + second t 1 0 u + second t 2 0 u =
      -t * (t * acceleration t u + (2*t+3) * drift t u + 3 * weight t 1 u) := by
  simp only [value,acceleration,drift]
  linear_combination t^2 * weight t 1 u * unit u

theorem ode (ht : 0 < t) :
    t * bend t + (2*t+3) * slope t + 3 * normalizer t 1 = 0 := by
  have hs (i) := integrable (section_cont (second_cont t i) 0)
  have a := (integrable (section_cont acceleration_cont t)).const_mul t
  have b := (integrable (section_cont drift_cont t)).const_mul (2*t+3)
  have c := (integrable (weight_cont t 1)).const_mul (3:ℝ)
  have z : (∫ u, second t 0 0 u + second t 1 0 u + second t 2 0 u ∂gaugeHaar) = 0 := by
    rw [integral_add (f:=fun u => second t 0 0 u + second t 1 0 u) ((hs 0).add (hs 1)) (hs 2),integral_add (hs 0) (hs 1)]
    simp only [second_zero,add_zero]
  simp_rw [combined] at z
  rw [integral_const_mul,integral_add (f:=fun u => t*acceleration t u + (2*t+3)*drift t u) (a.add b) c,integral_add a b,
    integral_const_mul,integral_const_mul,integral_const_mul] at z
  exact (mul_eq_zero.mp z).resolve_left (neg_ne_zero.mpr ht.ne')

end
end XuGap.WilsonMoment
#print axioms XuGap.WilsonMoment.combined
#print axioms XuGap.WilsonMoment.ode
