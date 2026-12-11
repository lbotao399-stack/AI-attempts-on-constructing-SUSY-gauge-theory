import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace D06AdjointOddCross153
-- Algebra of exact weighted variance and the minimizer at weighted mean.
theorem weighted_variance (z a b c : ℝ) :
    (b-2*c*a+c^2*z)*z = (b*z-a^2)+(a-c*z)^2 := by ring
theorem variance_minimum (z a b c : ℝ) :
    b*z-a^2 ≤ (b-2*c*a+c^2*z)*z := by
  have h := weighted_variance z a b c
  nlinarith [h, sq_nonneg (a-c*z)]
-- A weighted second moment at the old center bounds the new normalized one.
theorem gate_second_moment (z a b M : ℝ) (hz : 0<z) (hb : b≤M) :
    b/z-(a/z)^2≤M/z := by
  have q := div_le_div_of_nonneg_right hb (le_of_lt hz)
  linarith [sq_nonneg (a/z)]
#print axioms weighted_variance
#print axioms variance_minimum
#print axioms gate_second_moment
end D06AdjointOddCross153
