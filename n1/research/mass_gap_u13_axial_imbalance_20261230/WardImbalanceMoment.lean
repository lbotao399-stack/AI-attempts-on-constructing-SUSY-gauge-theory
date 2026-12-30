import XuGap.WardImbalanceSize
import XuGap.WardImbalanceDifference

/-!
# Two unequal positive masses suffice for the full index second moment
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

variable (hm : 0 < m)
include hm

theorem moment_bound (t : ℝ) : t^2 * moment r m ≤ 4 * excess r m t := by
  rw [moment,excess_eq r m hm,← integral_const_mul,← integral_const_mul]
  refine integral_mono ((sq_int r m hm).const_mul _) ((cost_int r m hm t).const_mul _) ?_
  intro U
  have h := cost_lower (t * (indexValue r U:ℝ)/2)
  change t^2 * (indexValue r U:ℝ)^2 ≤ 4 * cost (t * (indexValue r U:ℝ)/2)
  linarith only [h]

theorem moment_reverse (t L : ℝ) (hL : ∀ U, gaugeDensity r.beta U ≠ 0 →
    |t * (indexValue r U:ℝ)/2| ≤ L) :
    (12-L^2) * 4 * excess r m t ≤ 12*t^2 * moment r m := by
  rw [moment,excess_eq r m hm,← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae ((cost_int r m hm t).const_mul _) ((sq_int r m hm).const_mul _) ?_
  filter_upwards [admitted r.beta m r.geometry.even] with U hu
  have h := cost_control (t * (indexValue r U:ℝ)/2) L (hL U hu)
  change (12-L^2) * 4 * cost (t * (indexValue r U:ℝ)/2) ≤
    12*t^2 * (indexValue r U:ℝ)^2
  linarith only [h]

theorem step_interval :
    (step r)^2 * moment r m ≤ 4 * excess r m (step r) ∧
    47 * (4 * excess r m (step r)) ≤ 48 * ((step r)^2 * moment r m) := by
  refine ⟨moment_bound r m hm _,?_⟩
  linarith only [moment_reverse r m hm (step r) (1/2) (step_bound r)]

#print axioms XuGap.WardImbalance.moment_bound
#print axioms XuGap.WardImbalance.moment_reverse
#print axioms XuGap.WardImbalance.step_interval

end XuGap.WardImbalance
