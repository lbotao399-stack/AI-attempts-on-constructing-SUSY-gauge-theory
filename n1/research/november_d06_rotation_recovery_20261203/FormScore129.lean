import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace D06R129FormScore

theorem saturated_cost (a B c : ℝ) (_hB : 0 ≤ B) (hc : 0 ≤ c)
    (h : 2*B*c ≤ a) : c*a-B*c^2 ≥ c*a/2 := by
  nlinarith [mul_le_mul_of_nonneg_right h hc]

theorem unsaturated_cost (a B : ℝ) (hB : 0 < B) :
    a*(a/(2*B))-B*(a/(2*B))^2 = a^2/(4*B) := by
  field_simp [ne_of_gt hB]
  ring

theorem quadratic_from_bounded_linear (a L c : ℝ) (ha : 0 ≤ a)
    (hL : 0 < L) (h : a ≤ L) (hc : 0 ≤ c) :
    c*a^2/L ≤ c*a := by
  apply (div_le_iff₀ hL).2
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hc ha)]

theorem product_trace_scalar (a b : ℝ) :
    |a*b|≤(a^2+b^2)/2 := by
  rw [abs_mul]
  have h := sq_nonneg (|a|-|b|)
  nlinarith [sq_abs a,sq_abs b]

#print axioms saturated_cost
#print axioms unsaturated_cost
#print axioms quadratic_from_bounded_linear
#print axioms product_trace_scalar
end D06R129FormScore
