import SeaDisk.Truncated

/-! An unconditional exponential bound on the share of all orders below a constant times the volume times squared bare mass. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : ℕ} {T R : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}
open Polynomial Finset
variable {U : Config n} {z : ℂ} {β : ℝ}
open MeasureTheory XuGap.OriginalMeasure
open scoped ComplexOrder
variable {tr : Trajectory} {a m t u v : ℝ} {d b N : ℕ} {M : ℕ → ℝ}

def width (n : ℕ) (m : ℝ) := (n:ℝ)^4 * m^2 / 100

theorem width_nn (n : ℕ) (m : ℝ) : 0 ≤ width n m := by unfold width; positivity

theorem width_le (n : ℕ) (m : ℝ) : 2 * width n m ≤ volumeRate n (m/2) m := by
  rw [width,volumeRate,uv_scale]
  linarith only [mul_nonneg (show 0 ≤ (n:ℝ)^4 by positivity) (sq_nonneg m)]

theorem order_cost_bound (d : ℕ) : (2:ℝ)^d ≤ Real.exp d := by
  rw [← mul_one (d:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) d

theorem low_small (hn : EvenBox n) (β : ℝ) (p : 0 ≤ m) (b : m ≤ 1)
    (h : (d:ℝ) ≤ width n m) : lowOrders n β m d ≤ Real.exp (-width n m) := by
  apply (low_bound (box_even hn) β p d).trans
  by_cases z : denominator (n:=n) β m = 0
  · rw [z,norm_zero,div_zero]
    exact (Real.exp_pos _).le
  rw [div_le_iff₀ (norm_pos_iff.mpr z)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (partition_floor hn β (show 0 ≤ m/2 by positivity) (by linarith) b) (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right ((order_cost_bound d).trans
    (Real.exp_le_exp.mpr (by linarith [width_le n m]))) (norm_nonneg _)

#print axioms SeaDisk.width
#print axioms SeaDisk.width_nn
#print axioms SeaDisk.width_le
#print axioms SeaDisk.order_cost_bound
#print axioms SeaDisk.low_small

end SeaDisk
end
