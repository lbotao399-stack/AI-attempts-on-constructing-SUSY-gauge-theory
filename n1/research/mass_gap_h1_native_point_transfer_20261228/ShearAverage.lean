import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.Deriv.Mul
import D4Bridge.SpinPolynomials

/-! A short average is invertible in any continuous one-parameter representation in a real Banach algebra. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hc : Continuous f) (hz : f 0 = 1) (hp : ∀ x y, f (x+y) = f x * f y)

include hc in
theorem average_slope (x : ℝ) : HasDerivAt (fun u => ∫ t in (0:ℝ)..u, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

include hc hz in
theorem unit_average : ∃ d : ℝ, IsUnit (d⁻¹ • ∫ t in (0:ℝ)..d, f t) := by
  have e := (average_slope hc 0).tendsto_slope_zero
  simp only [zero_add, intervalIntegral.integral_same, sub_zero, hz] at e
  exact (e.eventually (Units.isOpen.eventually_mem (isUnit_one (M := E)))).exists

include hc hp in
theorem orbit_integral (x d : ℝ) :
    f x * (∫ t in (0:ℝ)..d, f t) =
      (∫ t in (0:ℝ)..(x+d), f t) - ∫ t in (0:ℝ)..x, f t := by
  let L := ContinuousLinearMap.mul ℝ E (f x)
  have r := L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 d (μ := volume))
  change (∫ t in (0:ℝ)..d, f x * f t) = f x * _ at r
  simp_rw [← hp x] at r
  rw [← r,intervalIntegral.integral_comp_add_left,add_zero]
  exact (intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 (x+d))
    (hc.intervalIntegrable 0 x)).symm

#print axioms XuGap.NativeSchwartz.average_slope
#print axioms XuGap.NativeSchwartz.unit_average
#print axioms XuGap.NativeSchwartz.orbit_integral
end XuGap.NativeSchwartz
