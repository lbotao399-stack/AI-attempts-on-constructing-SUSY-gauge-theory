import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace SpectatorContact

theorem wilson_denominator (w₁ w₂ w₃ w₄ : ℝ) :
    (w₁+w₂+w₃+w₄)^2 + (2*w₁-w₁^2)+(2*w₂-w₂^2)+(2*w₃-w₃^2)+(2*w₄-w₄^2)
      = 2*((1+w₂+w₃+w₄)*w₁+(w₂+w₃+w₄)+(w₂*w₃+w₂*w₄+w₃*w₄)) := by ring

theorem transverse_pair_bound (u v w : ℝ) :
    2*(u*v+u*w+v*w) ≤ (u+v+w)^2 := by
  nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w]

theorem scalar_derivative_numerator (w s c : ℝ) :
    ((1+s)*w+s+c)-(w+s)*(1+s)=c-s^2 := by ring

theorem derivative_negative (s c : ℝ) (hs : 0 < s) (hc : 2*c ≤ s^2) :
    c-s^2 < 0 := by nlinarith [sq_pos_of_pos hs]

theorem positive_pair_derivatives (s c p d b : ℝ) (hs : 0 < s) (hc : 2*c ≤ s^2)
    (hp : p ≠ 0) (hd : 0 < d) (hb : 0 < b) :
    ((c-s^2)*p/d)*(-p/b) > 0 := by
  have h : 0 < s^2-c := by linarith [derivative_negative s c hs hc]
  have h₂ : 0 < p^2 := sq_pos_of_ne_zero hp
  have h₃ : ((c-s^2)*p/d)*(-p/b) = (s^2-c)*p^2/(d*b) := by
    rw [div_mul_div_comm]
    congr 1
    ring
  rw [h₃]
  exact div_pos (mul_pos h h₂) (mul_pos hd hb)

theorem polarized_contact (fy fz fyz fzy : ℝ) :
    (fy+fz)/2-(fyz+fzy)/2 = (fy+fz-fyz-fzy)/2 := by ring

theorem four_normal_diagonal (b : ℝ) :
    ((b+b+b+0)/4) = 3*b/4 := by ring

theorem pair_extension (a b : ℝ) :
    |(a+b)/2| ≤ (|a|+|b|)/2 := by
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (abs_add_le a b) (by norm_num)

#print axioms wilson_denominator
#print axioms transverse_pair_bound
#print axioms scalar_derivative_numerator
#print axioms derivative_negative
#print axioms positive_pair_derivatives
#print axioms polarized_contact
#print axioms four_normal_diagonal
#print axioms pair_extension
end SpectatorContact
