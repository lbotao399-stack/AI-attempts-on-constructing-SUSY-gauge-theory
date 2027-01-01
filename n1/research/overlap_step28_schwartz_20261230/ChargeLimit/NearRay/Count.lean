import ChargeLimit.NearRay.Witness
import ChargeLimit.NearRay.Radius
import ChargeLimit.FlatDet.Vacuum

/-! A common number of samples proportional to the quadratic volume error, rounded up, with an additive constant. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.NearRay

open Matrix
open ComplexLink (Patch block)
open FlatCost (Budget scaled)
open Bulk (count)
open Chart.Coordinates (vector vector_bound)
open scoped NNReal
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N} {z : ℂ} {P : Patch} {r d : ℝ}
open FlatDet (reference vacuum)
variable {D n j : ℕ} {t : ℝ} {V : GaugeField N}

def steps (H : Disk) (N : ℕ+) (r : ℝ) := ⌈H.K * r^2 * count N⌉₊ + 1

lemma steps_pos (H : Disk) (N : ℕ+) (r : ℝ) : 0 < steps H N r := Nat.succ_pos _

lemma steps_le (H : Disk) (N : ℕ+) (r : ℝ) : (steps H N r:ℝ) ≤ H.K * r^2 * count N + 2 := by
  have hp := H.good
  rw [steps,Nat.cast_add,Nat.cast_one]
  linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ H.K * r^2 * count N)]

lemma walls (H : Disk) (N : ℕ+) (r : ℝ) :
    Real.exp (H.K * r^2 * count N) ≤ 4^steps H N r := by
  have he : H.K * r^2 * count N ≤ (steps H N r:ℝ)*1 := by
    rw [steps,Nat.cast_add,Nat.cast_one,mul_one]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_three.le.trans (by norm_num)) _

theorem good (H : Disk) (cut : Lattice N) (hd : 0 < D) (ha : ‖A‖ ≤ r) (hr : r ≤ H.radius) :
    ∃ j, j < steps H N r ∧ 1 ≤ factor D (steps H N r) *
      ‖ray cut A (turn D (steps H N r) j)‖ := by
  simpa only [add_sub_cancel] using witness (H.analytic cut ha hr) hd (steps_pos H N r)
    (walls _ _ _) (by simp [center])

end ChargeLimit.NearRay
