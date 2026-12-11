import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Exp

namespace D06SymmetricDrive142

/-- Exact remainder before division by the genuine sign-specific normalizer. -/
theorem normalized_remainder (s g A m Ebar E : ℝ) :
    1+s*g+s^2*A+E -
        (1+s^2*m+Ebar)*(1+s*g+s^2*(A-m)) =
      E-Ebar-(s^2*m+Ebar)*(s*g+s^2*(A-m)) := by ring

/-- The whole second-order observable, not only its constant part, cancels. -/
theorem symmetric_identity (s g b ep em : ℝ) (hs : s ≠ 0) :
    ((1+s*g+s^2*b+ep)-(1-s*g+s^2*b+em))/(2*s) - g =
      (ep-em)/(2*s) := by field_simp; ring

theorem symmetric_budget (s K ep em : ℝ) (hs : 0 < s)
    (hp : |ep| ≤ s^3*K) (hm : |em| ≤ s^3*K) :
    |(ep-em)/(2*s)| ≤ s^2*K := by
  rw [abs_div, abs_of_pos (by positivity : 0 < 2*s)]
  apply (div_le_iff₀ (by positivity : 0 < 2*s)).2
  calc
    |ep-em| ≤ |ep|+|em| := abs_sub _ _
    _ ≤ s^3*K+s^3*K := add_le_add hp hm
    _ = s^2*K*(2*s) := by ring

/-- Scale a one-dimensional polynomial Markov inequality already stated
on the reference interval; no assertion of the analytic inequality itself. -/
theorem scale_third (T L R j : ℝ) (hT : 0 < T)
    (h : T * |j| ≤ R^2*L) : |j| ≤ R^2*L/T := by
  apply (le_div_iff₀ hT).2
  simpa only [mul_comm (|j|) T] using h

/-- The physically weighted symmetric error after choosing ε=a b. -/
theorem symmetric_price (a b B J : ℝ) (ha : a ≠ 0) :
    ((a*b)^2*(B^2+J))/a^2 = b^2*(B^2+J) := by field_simp

#print axioms normalized_remainder
#print axioms symmetric_identity
#print axioms symmetric_budget
#print axioms scale_third
#print axioms symmetric_price
end D06SymmetricDrive142
