import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace D06R121Soft

-- Squared box response A_b at a fine branch and a true alias (same coarse numerator).
theorem triangular_alias (Y B x z : ℝ) (hY : Y ≠ 0) (hB : B ≠ 0)
    (hx : x ≠ 0) (hz : z ≠ 0) :
    (Y / (B^2*z))^2 / (Y / (B^2*x))^2 = (x/z)^2 := by
  field_simp

-- Fine-bin signed contact remainder after cancelling a constant and a quadratic jet.
theorem even_jet_stencil (r c d v e1 e2 e4 : ℝ) :
    (c+d*v^2+e1) - (1+r)*(c+d*(2*v)^2+e2) + r*(c+d*(4*v)^2+e4)
      = (12*r-3)*d*v^2+e1-(1+r)*e2+r*e4 := by ring

-- Coarse innovations of two neighboring cell scores: lag ≤1 clock polynomial.
theorem lag_one_stencil (a g x y z : ℝ) (h : y < z) :
    (a+2*g*(1-x/2))-(1+(y-x)/(z-y))*(a+2*g*(1-y/2))+
      ((y-x)/(z-y))*(a+2*g*(1-z/2))=0 := by
  field_simp [ne_of_gt (sub_pos.mpr h)]
  ring

-- Finite geometric box average factor, q=e^{-h}, Q=q^b, b is the scale.
theorem box_factor (q Q b : ℝ) (hq : q ≠ 0) (hQ : Q ≠ 0)
    (hone : q ≠ 1) (hb : b ≠ 0) :
    (1/b)*((1-Q)/(1-q))*((1-Q)/(1-q))*(q/Q) =
      ((1-Q)^2/Q)/(b*((1-q)^2/q)) := by
  have h : 1-q ≠ 0 := sub_ne_zero.mpr hone.symm
  field_simp

-- Finite positive coarse three-node kernel, including its original signed coefficients.
theorem coarse_box_integrand (s x y z F c : ℝ) (hx : 0 < s+x)
    (hy : 0 < s+y) (hz : 0 < s+z) (h : y < z) :
    F*(c/(s+x)-(1+(y-x)/(z-y))*(c/(s+y))+(y-x)/(z-y)*(c/(s+z))) =
    F*c*(y-x)*(z-x)/((s+x)*(s+y)*(s+z)) := by
  field_simp [ne_of_gt hx,ne_of_gt hy,ne_of_gt hz,ne_of_gt (sub_pos.mpr h)]
  ring

theorem kernel_nonnegative (s x y z F c : ℝ) (hx : 0 < s+x) (hxy : x ≤ y)
    (hyz : y ≤ z) (hF : 0 ≤ F) (hc : 0 ≤ c) :
    0 ≤ F*c*(y-x)*(z-x)/((s+x)*(s+y)*(s+z)) := by
  have hy : 0 < s+y := by linarith
  have hz : 0 < s+z := by linarith
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hF hc)
    (sub_nonneg.mpr hxy)) (sub_nonneg.mpr (hxy.trans hyz))) (by positivity)

-- Correct o(W²) power accounting given M (sqrt(W) b)^4 ≤ ε.
theorem square_price (M W b t ε : ℝ) (h : t^2 = W) (hh : M*(t*b)^4 ≤ ε) :
    M*(W*b)^4 ≤ W^2*ε := by
  calc M*(W*b)^4 = W^2*(M*(t*b)^4) := by rw [← h]; ring
       _ ≤ W^2*ε := mul_le_mul_of_nonneg_left hh (sq_nonneg W)

#print axioms triangular_alias
#print axioms even_jet_stencil
#print axioms lag_one_stencil
#print axioms box_factor
#print axioms coarse_box_integrand
#print axioms kernel_nonnegative
#print axioms square_price

end D06R121Soft
