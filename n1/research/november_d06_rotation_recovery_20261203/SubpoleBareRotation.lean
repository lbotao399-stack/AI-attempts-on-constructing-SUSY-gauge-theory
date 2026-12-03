import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

namespace SubpoleBareRotation

theorem inverse_reg_difference (s d : ℝ) (hs : 0 < s) :
    1/s - s/(s^2+d^2) = d^2/(s*(s^2+d^2)) := by
  have h : 0 < s^2+d^2 := by positivity
  field_simp
  ring

theorem inverse_reg_low (s d : ℝ) (hs : 0 < s) :
    d^2/(s*(s^2+d^2)) ≤ 1/s := by
  have h : 0 < s^2+d^2 := by positivity
  apply (div_le_iff₀ (mul_pos hs h)).mpr
  calc
    d^2 ≤ s^2+d^2 := by linarith [sq_nonneg s]
    _ = 1/s*(s*(s^2+d^2)) := by field_simp

theorem inverse_reg_high (s d : ℝ) (hs : 0 < s) :
    d^2/(s*(s^2+d^2)) ≤ d^2/s^3 := by
  have h : 0 < s^2+d^2 := by positivity
  apply (div_le_iff₀ (mul_pos hs h)).mpr
  have h' : 0 < s^3 := by positivity
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ h').mpr
  nlinarith [mul_nonneg (sq_nonneg d) (mul_nonneg hs.le (sq_nonneg d))]

theorem wilson_symbol_floor (w1 w2 w3 w4 : ℝ)
    (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) (h4 : 0 ≤ w4) :
    2*(w1+w2+w3+w4) ≤
       (w1+w2+w3+w4)^2+(2*w1-w1^2)+(2*w2-w2^2)+(2*w3-w3^2)+(2*w4-w4^2) := by
  nlinarith [mul_nonneg h1 h2,mul_nonneg h1 h3,mul_nonneg h1 h4,
    mul_nonneg h2 h3,mul_nonneg h2 h4,mul_nonneg h3 h4]

theorem regularizer_scale (t : ℝ) (ht : 0 < t) :
    (t^4)^2*(t^5)^4/(t^32) = 1/t^4 := by
  field_simp

theorem locality_scale (t : ℝ) (ht : 0 < t) :
    (1/t^4)*(t^5) = t := by
  field_simp

theorem dilation_factor {A : Type} [Ring A] (J i : A)
    (hi : Commute J i) :
    (J-i)*(J+i)=J^2-i^2 := by
  have h := hi.eq
  calc
    (J-i)*(J+i)=J^2+(J*i-i*J)-i^2 := by noncomm_ring
    _=J^2-i^2 := by rw [h,sub_self,add_zero]

end SubpoleBareRotation
#print axioms SubpoleBareRotation.inverse_reg_difference
#print axioms SubpoleBareRotation.inverse_reg_low
#print axioms SubpoleBareRotation.inverse_reg_high
#print axioms SubpoleBareRotation.wilson_symbol_floor
#print axioms SubpoleBareRotation.regularizer_scale
#print axioms SubpoleBareRotation.locality_scale
#print axioms SubpoleBareRotation.dilation_factor
