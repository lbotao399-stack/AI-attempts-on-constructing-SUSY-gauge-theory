import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace D06TwiceHeldIBPBarrier169

theorem reciprocal_numerator (u s : ℚ) :
    (u + s*u*(1-u))*(1-s+s*u) + u*s^2*(1-u)^2 = u := by ring

theorem mean_h4 : (4 : ℚ) * (1/8) - 1/2 = 0 := by norm_num

theorem variance_h4 : (4 : ℚ) * (7/128) + 12*(3/640) - (1/2)^2 = 1/40 := by
  norm_num

theorem signed_margin (s : ℚ) (hs : s = 1/100) :
    -s/40+s^2/(2*(1-s)) < -s/80 := by
  subst s
  norm_num

theorem mean_drift_lower (p u v : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (p*u + (1-p)*v)^2 ≤ p*u^2 + (1-p)*v^2 := by
  have h1 : 0 ≤ 1-p := by linarith
  have h2 : 0 ≤ p*(1-p)*(u-v)^2 := mul_nonneg (mul_nonneg hp h1) (sq_nonneg _)
  linarith only [h2, show p*u^2+(1-p)*v^2-(p*u+(1-p)*v)^2 =
    p*(1-p)*(u-v)^2 by ring]

#print axioms reciprocal_numerator
#print axioms mean_h4
#print axioms variance_h4
#print axioms signed_margin
#print axioms mean_drift_lower

end D06TwiceHeldIBPBarrier169
