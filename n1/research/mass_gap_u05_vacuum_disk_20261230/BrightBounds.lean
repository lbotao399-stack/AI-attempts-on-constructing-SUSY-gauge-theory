import SeaDisk.UpperSeries
import SeaDisk.Positive

/-! Nonnegative coefficients give sharp radial control and a comparison of finite series with a geometric series. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators
open Polynomial
variable {P Q : ℂ[X]} {z y : ℂ} {d k j : ℕ} {r b : ℝ}
open scoped ComplexOrder
open Finset

theorem Bright.norm_eval (h : Bright P) (q : P.natDegree ≤ d) (p : 0 ≤ r) :
    ‖P.eval (r:ℂ)‖ = ∑ j ∈ range (d+1), ‖P.coeff j‖ * r^j := by
  have t : P.eval (r:ℂ) = ((∑ j ∈ range (d+1), ‖P.coeff j‖ * r^j : ℝ):ℂ) := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le q),Complex.ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_mul,Complex.ofReal_pow,← axis_norm (h j)]
  rw [t,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact sum_nonneg fun _ _ => by positivity

theorem Bright.single (h : Bright P) (q : P.natDegree ≤ d) (p : 0 ≤ r) (g : j ≤ d) :
    ‖P.coeff j‖ * r^j ≤ ‖P.eval (r:ℂ)‖ := by
  rw [h.norm_eval q p]
  exact single_le_sum (f:=fun k => ‖P.coeff k‖*r^k) (fun _ _ => by positivity)
    (mem_range.mpr (Nat.lt_succ_of_le g))

theorem Bright.radius (h : Bright P) (q : P.natDegree ≤ d) (p : ‖z‖ ≤ r) :
    ‖P.eval z‖ ≤ ‖P.eval (r:ℂ)‖ := by
  rw [h.norm_eval q ((norm_nonneg z).trans p),eval_eq_sum_range' (Nat.lt_succ_of_le q)]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) p j) (norm_nonneg _)

theorem Bright.cap (h : Bright P) (q : P.natDegree ≤ d) (p : 0 ≤ r) (a : 0 ≤ b)
    (e : b*r ≤ 1/2) (g : ∀ j, j ≤ d → ‖P.coeff j‖ ≤ b^j) : ‖P.eval (r:ℂ)‖ ≤ 2 := by
  rw [h.norm_eval q p]
  apply le_trans _ (half_series (mul_nonneg a p) e (d+1))
  refine sum_le_sum fun j hj => ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (g _ (Nat.lt_succ_iff.mp (mem_range.mp hj))) (pow_nonneg p _)

#print axioms SeaDisk.Bright.norm_eval
#print axioms SeaDisk.Bright.single
#print axioms SeaDisk.Bright.radius
#print axioms SeaDisk.Bright.cap

end SeaDisk
end
