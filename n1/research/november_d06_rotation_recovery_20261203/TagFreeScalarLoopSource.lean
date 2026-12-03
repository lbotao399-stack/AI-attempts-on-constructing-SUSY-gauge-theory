import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace TagFreeScalarLoopSource

theorem cheb_root_param (M s : ℝ) (hM : 0<M) (hs : 0<s) (h : s<M) :
    (M^2+s^2)/(M^2-s^2)=((M+s)/(M-s)+(M-s)/(M+s))/2 := by
  have h1 : 0<M-s := by linarith
  have h2 : 0<M+s := by linarith
  have h3 : 0<M^2-s^2 := by nlinarith [mul_pos h1 h2]
  field_simp [ne_of_gt h1,ne_of_gt h2,ne_of_gt h3]; ring

theorem cheb_step_pair (r a b : ℝ) (hr : r≠0) :
    2*((r+1/r)/2)*((a*r+b/r)/2)-(a+b)/2=(a*r^2+b/r^2)/2 := by
  field_simp [hr]; ring

theorem filter_residual (p t r : ℝ) (ht : t≠0) (hp : p=(1-r)/t) : 1-t*p=r := by
  rw [hp]
  field_simp [ht]; ring

theorem filter_error_numerator (p t : ℝ) (ht : t≠0) : p-1/t=-(1-t*p)/t := by
  field_simp [ht]; ring

theorem inverse_error_bound (t lo r eps : ℝ) (ht : 0<lo) (hl : lo≤t)
    (he : 0≤eps) (hr : |r|≤eps) : |r|/t≤eps/lo := by
  have hp : 0<t := lt_of_lt_of_le ht hl
  apply (div_le_div_iff₀ hp ht).2
  calc |r| * lo ≤ eps*lo := mul_le_mul_of_nonneg_right hr ht.le
       _ ≤ eps*t := mul_le_mul_of_nonneg_left hl he

theorem frequency_step (u v A B : ℝ) (hu : |u|≤A) (hv : |v|≤B) : |u+v|≤A+B := by
  exact le_trans (abs_add_le u v) (add_le_add hu hv)

theorem curvature_coeff_price (beta n : ℝ) : (beta*n^3)*(n^5)^2=beta*n^13 := by ring

theorem engineering_square (a f g : ℝ) (ha : a≠0) :
    a*(f/a^2)*(g/a^2)=f*g/a^3 := by field_simp [ha]

theorem covariance_scale (a f g : ℝ) (ha : a≠0) :
    a^8*(f/a^3)*(g/a^3)=a^2*f*g := by field_simp [ha]

#print axioms cheb_root_param
#print axioms cheb_step_pair
#print axioms filter_residual
#print axioms filter_error_numerator
#print axioms inverse_error_bound
#print axioms frequency_step
#print axioms curvature_coeff_price
#print axioms engineering_square
#print axioms covariance_scale
end TagFreeScalarLoopSource
