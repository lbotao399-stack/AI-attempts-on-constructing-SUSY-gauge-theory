import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
namespace CollarHessian

theorem wilson_square (m a b c d : ℝ) :
    (m+a+b+c+d)^2+2*(a+b+c+d)-a^2-b^2-c^2-d^2
      =m^2+2*(1+m)*(a+b+c+d)+2*(a*b+a*c+a*d+b*c+b*d+c*d) := by ring

theorem marked_mass_floor (beta c b l m : ℝ)
    (hbeta : 0 < beta) (hc : 0 ≤ c) (hl : 0 ≤ l*c)
    (hscale : l*c ≤ beta) (hm : -b/beta ≤ m) :
    (c/2-b)/beta ≤ m+c/(beta+l*c) := by
  have hp : 0 < beta+l*c := by linarith
  have h₂ : c/(2*beta) ≤ c/(beta+l*c) := by
    apply (div_le_div_iff₀ (by linarith : 0 < 2*beta) hp).2
    exact mul_le_mul_of_nonneg_left (by linarith) hc
  have h₃ : (c/2-b)/beta = -b/beta+c/(2*beta) := by
    field_simp
    ring
  rw [h₃]
  linarith only [hm,h₂]

theorem marked_mass_strict (c b : ℝ) (hb : 0 < b) (h : b < c/4) :
    0 < c/2-b := by linarith

theorem symmetric_pair_form (a b : ℝ) :
    2*a*b=a^2+b^2-(a-b)^2 := by ring

theorem gauge_quotient_norm (x y : ℝ) (hx : 0 < x)
    (h : x^2 ≤ 2*x*y) : x ≤ 2*y := by
  by_contra! hf
  have hlt := mul_lt_mul_of_pos_left hf hx
  nlinarith only [h,hlt]

theorem adjoint_charge_square :
    (-2:ℝ)^2+0^2+2^2=8 := by norm_num

theorem haar_scaled_second (beta : ℝ) :
    (1/3:ℝ)*2/beta=(2/3:ℝ)/beta := by ring

#print axioms wilson_square
#print axioms marked_mass_floor
#print axioms marked_mass_strict
#print axioms symmetric_pair_form
#print axioms gauge_quotient_norm
#print axioms adjoint_charge_square
#print axioms haar_scaled_second
end CollarHessian
