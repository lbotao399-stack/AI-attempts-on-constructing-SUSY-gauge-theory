import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace D06.FrameSchurGuard146

/-- A time-independent exactly horizontal test frame can miss the static high-sector contribution. -/
theorem staticCorrection (x : ℚ) :
    x ^ 2 - (x / 2) * (1 / 2) * (x / 2) = 7 * x ^ 2 / 8 := by ring

/-- Quartic coefficient lost by the frame-only read, when x = 1 − cos(k) = k²/2 + O(k⁴). -/
theorem lostFourthDerivative :
    (24 : ℚ) * ((1/2)^2 / 8) = 3/4 := by norm_num

/-- The symmetric two-by-two comparator is nonnegative; completing the square gives the same static Schur complement. -/
theorem fullQuadratic (x a b : ℝ) :
    x^2 * a^2 + x*a*b + 2*b^2 =
      (7/8)*x^2*a^2 + 2*(b+x*a/4)^2 := by ring

theorem nonnegativeFullQuadratic (x a b : ℝ) :
    0 ≤ x^2 * a^2 + x*a*b + 2*b^2 := by
  rw [fullQuadratic]
  positivity

#print axioms staticCorrection
#print axioms lostFourthDerivative
#print axioms fullQuadratic
#print axioms nonnegativeFullQuadratic
end D06.FrameSchurGuard146
