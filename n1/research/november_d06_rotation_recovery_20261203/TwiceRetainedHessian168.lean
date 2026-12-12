import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Finite algebra only, not the compact-sphere analytic estimates. -/
namespace D06TwiceRetained168

theorem first_normalized_difference (a b c d : ℚ) :
    (a + b) - (c + d) = (a - c) + (b - d) := by ring

theorem centered_law_remainder (u v k : ℚ) :
    (u - k) - (v - k) = u - v := by ring

theorem second_normalized_covariance (egf egr er vf vr : ℚ) :
    (egf + egr + vf) - (er + vr) =
      egf + ((egr - er) + (vf - vr)) := by ring

theorem normalized_square (g f mg mf : ℚ) :
    (g + f)^2 - (mg + mf)^2 =
      g^2 - mg^2 + 2*(g*f - mg*mf) + (f^2-mf^2) := by ring

theorem matched_stationary_jet (b t w : ℚ) :
    b*(w+t)^2 - 2*b*(w+t)*t + b*t*t = b*w^2 := by ring

#print axioms first_normalized_difference
#print axioms centered_law_remainder
#print axioms second_normalized_covariance
#print axioms normalized_square
#print axioms matched_stationary_jet

end D06TwiceRetained168
