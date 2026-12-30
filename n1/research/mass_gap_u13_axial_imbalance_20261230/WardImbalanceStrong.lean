import XuGap.WardImbalanceHalve
import XuGap.WardImbalanceBounds

/-!
# Uniform exponential tails in the physical index second moment
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def strong (t : ℝ) :=
  ∫ U, (indexValue r U:ℝ)^2 * Real.exp (|t * (indexValue r U:ℝ)/2|/2) ∂law r m

variable (hm : 0 < m)
include hm

theorem strong_int (t : ℝ) :
    Integrable (fun U => (indexValue r U:ℝ)^2 *
      Real.exp (|t * (indexValue r U:ℝ)/2|/2)) (law r m) :=
  integrable_charge r m hm (f := fun x : ℝ => x^2*Real.exp (|t*x/2|/2)) (by fun_prop)

theorem strong_bound (t : ℝ) :
    t^2 * strong r m t ≤ 16 * excess r m t := by
  rw [strong,excess_eq r m hm,← integral_const_mul,← integral_const_mul]
  refine integral_mono ((strong_int r m hm t).const_mul _) ((cost_int r m hm t).const_mul _) ?_
  intro U
  change t^2 * ((indexValue r U:ℝ)^2 * Real.exp (|t * (indexValue r U:ℝ)/2|/2)) ≤
    16 * cost (t * (indexValue r U:ℝ)/2)
  linarith only [weighted_cost (t * (indexValue r U:ℝ)/2)]

theorem moment_strong (t : ℝ) : moment r m ≤ strong r m t := by
  refine integral_mono (sq_int r m hm) (strong_int r m hm t) ?_
  intro U
  exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))

theorem paid_by_quartet (t : ℝ) :
    t^2 * strong r m t ≤ 32*(quartet r m t-1) := by
  have hb := strong_bound r m hm t
  unfold excess at hb
  unfold quartet productAt
  linarith only [hb,cubic_response r m hm t,cubic_response r m hm (-t)]

#print axioms XuGap.WardImbalance.strong
#print axioms XuGap.WardImbalance.strong_int
#print axioms XuGap.WardImbalance.strong_bound
#print axioms XuGap.WardImbalance.moment_strong
#print axioms XuGap.WardImbalance.paid_by_quartet

end XuGap.WardImbalance
