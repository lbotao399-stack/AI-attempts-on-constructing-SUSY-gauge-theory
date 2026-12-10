import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open scoped BigOperators
namespace WardSecondScore130

theorem score_sign (b c div f g E : ℝ) (hE : E = -2*g*(b+c)+f-div) :
    -g*b/2 = E/4+g*c/2-f/4+div/4 := by rw [hE]; ring

theorem Haar_cancel (p pminus pplus : ℝ) :
    (3/8:ℝ)*p - (3/16:ℝ)*((p+pminus)/2+(pplus+p)/2)
    = (3/8:ℝ)*(p-(pminus+2*p+pplus)/4) := by ring

-- Covariant Bianchi square after expanding the bilinear form.
theorem bianchi_square (q r inner inc : ℝ) (h : inc=q+2*inner+r) :
    -inc/4 = -q/4-inner/2-r/4 := by rw [h]; ring

theorem mixed_weight (w h : ℝ) (hw : 0 < w) (hh : 0 < h) :
    w^2/(w^2+h^2)*h ≤ w/2 := by
  have hpos : 0 < w^2+h^2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  have h3 : 0 ≤ w*(h-w)^2 := mul_nonneg (le_of_lt hw) (sq_nonneg _)
  linarith [show w*(h-w)^2 = w*h^2-2*w^2*h+w^3 by ring]

theorem higher_difference_weight (w h H : ℝ) (hw : 0 < w) (hh : 0 ≤ h)
    (hH : h ≤ H) :
    w^2/(w^2+h^2)*h^4 ≤ w^2*H^2 := by
  have hpos : 0 < w^2+h^2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  have hsq : h^2 ≤ H^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hH) (show 0 ≤ H+h by linarith)]
  have ha : w^2*h^2*h^2 ≤ w^2*h^2*H^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hb : 0 ≤ w^2*H^2*w^2 := by positivity
  linarith [show w^2*h^4 = w^2*h^2*h^2 by ring,
      show w^2*H^2*(w^2+h^2) = w^2*h^2*H^2+w^2*H^2*w^2 by ring]

#print axioms score_sign
#print axioms Haar_cancel
#print axioms bianchi_square
#print axioms mixed_weight
#print axioms higher_difference_weight
end WardSecondScore130
