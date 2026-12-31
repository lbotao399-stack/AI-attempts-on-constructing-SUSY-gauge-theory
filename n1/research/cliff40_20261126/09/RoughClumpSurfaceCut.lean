import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
namespace RoughClumpSurfaceCut

theorem normalized_ratio (a b z r : ℝ) (ha : 0 < a)
    (haz : a ≤ z) (hz : z ≤ b) (hr : a ≤ r) (hrb : r ≤ b) :
    a / b ≤ r / z ∧ r / z ≤ b / a := by
  have hz0 : 0 < z := lt_of_lt_of_le ha haz
  have hb0 : 0 < b := lt_of_lt_of_le hz0 hz
  constructor
  · apply (div_le_div_iff₀ hb0 hz0).2
    exact le_trans (mul_le_mul_of_nonneg_left hz ha.le)
      (mul_le_mul_of_nonneg_right hr hb0.le)
  · apply (div_le_div_iff₀ hz0 ha).2
    exact le_trans (mul_le_mul_of_nonneg_right hrb ha.le)
      (mul_le_mul_of_nonneg_left haz hb0.le)

theorem surface_error (D K C : ℝ) :
    (Real.exp (2*D) * (Real.exp K - 1) + (Real.exp (2*D)-1)) * Real.exp C =
    (Real.exp (2*D+K)-1)*Real.exp C := by
  rw [Real.exp_add]
  ring

theorem cold_margin (beta c k B P : ℝ) (h : B+P ≤ c*beta*k/2) :
    B+P-c*beta*k ≤ -(c*beta*k/2) := by linarith

theorem block_sum
    (a b d A : ℝ) (_ha : 0 ≤ A) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hab : a ≤ A) :
    a*d*b ≤ A*d*b := by
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hd) hb

#print axioms normalized_ratio
#print axioms surface_error
#print axioms cold_margin
#print axioms block_sum
end RoughClumpSurfaceCut
