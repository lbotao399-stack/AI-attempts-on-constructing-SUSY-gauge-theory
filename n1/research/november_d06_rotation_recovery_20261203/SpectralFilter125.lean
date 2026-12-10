import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Polynomial
namespace D06R125Filter

-- q^N is denoted by t; x=q^d. Both directions use one and the same polynomial.
theorem two_arcs (P : ℝ[X]) (x t : ℝ) :
    ∑ j ∈ (P^2).support, (P^2).coeff j * (x^j+t*(x⁻¹)^j) =
    P.eval x ^ 2+t*(P.eval x⁻¹)^2 := by
  simp_rw [mul_add, ← mul_left_comm t _ (_ ^ _)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  change (P^2).sum (fun j a => a*x^j) + t*(P^2).sum (fun j a => a*(x⁻¹)^j) = _
  rw [← eval_eq_sum, ← eval_eq_sum]
  simp

theorem tie_vanishes (P : ℝ[X]) (h : P.eval 1 = 0) :
    ∑ j ∈ (P^2).support, (P^2).coeff j = 0 := by
  have hh : (P^2).eval 1 = 0 := by simp [h]
  rw [eval_eq_sum, Polynomial.sum_def] at hh
  simpa using hh

theorem thermal_positive (P : ℝ[X]) (x t : ℝ) (ht : 0 ≤ t) :
    0 ≤ (P.eval x)^2 + t*(P.eval x⁻¹)^2 := by positivity

theorem support_sandwich (d target guard p ret : ℝ)
    (hp : (1-d)*target ≤ p) (hg : p ≤ guard + d)
    (hr : 0 ≤ ret) (hb : ret ≤ d) :
    (1-d)*target ≤ p+ret ∧ p+ret ≤ guard+2*d := by
  constructor <;> linarith

-- A sum of finite true thermal weights is covered by the physical DC budget.
theorem dc_dominates (q qN : ℝ) (hq : 0 ≤ q) (hlt : q < 1) (hn : qN ≤ q) :
    1 ≤ (1-qN)*(1+q)/(1-q) := by
  apply (le_div_iff₀ (sub_pos.mpr hlt)).mpr
  have h := mul_le_mul_of_nonneg_right (sub_le_sub_left hn 1) (by linarith : 0 ≤ 1+q)
  nlinarith [mul_nonneg hq (sub_nonneg.mpr hlt.le)]

#print axioms two_arcs
#print axioms tie_vanishes
#print axioms thermal_positive
#print axioms support_sandwich
#print axioms dc_dominates
end D06R125Filter
