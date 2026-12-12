import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace D06.EndpointMartingale165

theorem product_increment (f g df dg : ℚ) :
    (f+df)*(g+dg) - f*g = f*dg+g*df+df*dg := by ring

theorem spectral_variance (x p : ℚ) :
    p - p*(1-x)^2 = p*(2*x-x^2) := by ring

theorem spectral_variance_cap (x p : ℚ) (hp : 0 ≤ p) (hx : 0 ≤ x) (h1 : p ≤ 1) :
    p*(2*x-x^2) ≤ 2*x := by
  have hs : 0 ≤ p*x^2 := mul_nonneg hp (sq_nonneg x)
  have ht : 0 ≤ (1-p)*(2*x) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem improved_price :
    (4 : ℚ)/3/4 = 1/3 ∧ (4 : ℚ)/3/2-(4/3)/4 = 1/3 ∧
    (2 : ℚ)/3-2/5 = 4/15 := by norm_num

theorem shorter_terminal_margin (k : ℚ) (hk : 0 < k) :
    (0 : ℚ) < 2*((4/5+k)/4)-2/5 := by linarith

#print axioms product_increment
#print axioms spectral_variance
#print axioms spectral_variance_cap
#print axioms improved_price
#print axioms shorter_terminal_margin

end D06.EndpointMartingale165
