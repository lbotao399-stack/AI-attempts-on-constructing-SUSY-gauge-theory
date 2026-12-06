import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
namespace LiftedGaugeCovariance

theorem reset_inverse {R : Type*} [Ring R] (G G' E : R)
    (h : G - G' = G*E*G') :
    (1+G*E)*(1-G'*E)=1 := by
  calc
    (1+G*E)*(1-G'*E) = 1+(G-G'-G*E*G')*E := by noncomm_ring
    _ = 1 := by rw [h]; noncomm_ring

theorem schur_scalar (a b c d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b-c*d)/(a*b)=1-(c*d)/(a*b) := by
  field_simp

theorem normalized_ratio_lower (l h r z : ℝ) (hl : 0 < l) (hh : 0 < h)
    (hr : l ≤ r) (hz₁ : l ≤ z) (hz₂ : z ≤ h) :
    l/h ≤ r/z := by
  have hz : 0 < z := lt_of_lt_of_le hl hz₁
  apply (div_le_div_iff₀ hh hz).2
  calc
    l*z ≤ l*h := mul_le_mul_of_nonneg_left hz₂ hl.le
    _ ≤ r*h := mul_le_mul_of_nonneg_right hr hh.le

theorem normalized_ratio_upper (l h r z : ℝ) (hl : 0 < l)
    (hr : r ≤ h) (hz : l ≤ z) (hh : 0 ≤ h) :
    r/z ≤ h/l := by
  have hz' : 0 < z := lt_of_lt_of_le hl hz
  apply (div_le_div_iff₀ hz' hl).2
  calc
    r*l ≤ h*l := mul_le_mul_of_nonneg_right hr hl.le
    _ ≤ h*z := mul_le_mul_of_nonneg_left hz hh

theorem covariance_error_split (joint u v u₀ v₀ : ℝ) :
    joint-u*v=(joint-u₀*v₀)-(u-u₀)*v₀-u*(v-v₀) := by ring

theorem three_term_budget (a b c t : ℝ)
    (ha : |a| ≤ t) (hb : |b| ≤ t) (hc : |c| ≤ t) :
    |a+b+c| ≤ 3*t := by
  have hab : |a+b| ≤ |a|+|b| := abs_add_le a b
  have habc : |a+b+c| ≤ |a+b|+|c| := abs_add_le (a+b) c
  linarith only [ha,hb,hc,hab,habc]

theorem symmetric_near_taylor (h c₀ c₁ c₂ c₃ c₄ : ℝ) :
    ((c₀+c₁*h+c₂*h^2+c₃*h^3+c₄*h^4)
      +(c₀-c₁*h+c₂*h^2-c₃*h^3+c₄*h^4))/2
       = c₀+c₂*h^2+c₄*h^4 := by ring

theorem physical_near_scale (a v r : ℝ) :
    a^2*v*a^4*r^8=a^2*(a^4*v)*r^8 := by ring

#print axioms reset_inverse
#print axioms schur_scalar
#print axioms normalized_ratio_lower
#print axioms normalized_ratio_upper
#print axioms covariance_error_split
#print axioms three_term_budget
#print axioms symmetric_near_taylor
#print axioms physical_near_scale
end LiftedGaugeCovariance
