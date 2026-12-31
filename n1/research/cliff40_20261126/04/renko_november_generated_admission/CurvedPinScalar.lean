import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CurvedPin

theorem shifted_energy (x u v d E : ℝ)
    (hx : 0 ≤ x) (hm : x ≤ 1/2592) (hd : 0 ≤ d) (hE : 0 ≤ E)
    (hu : u ≤ 2*v+2*d+27*E) :
    0 ≤ 3*(d+E/2-x*u)+6*x*v := by
  have hxu := mul_le_mul_of_nonneg_left hu hx
  have h1 : 0 ≤ (1-2*x)*d := mul_nonneg (by linarith) hd
  have h2 : 0 ≤ (1-54*x)*E := mul_nonneg (by linarith) hE
  nlinarith only [hxu,h1,h2]

theorem shifted_minorization (s a a0 x : ℝ)
    (h : a+6*x ≥ s*(a0+6*x)) : a ≥ s*a0-6*x*(1-s) := by
  linarith

theorem gram_young (s a b : ℝ) (hs : s < 1) :
    (a+b)^2 ≥ s*a^2-s*b^2/(1-s) := by
  have hpos : 0 < 1-s := sub_pos.mpr hs
  have h : s*a^2-(a+b)^2 ≤ s*b^2/(1-s) := by
    apply (le_div_iff₀ hpos).mpr
    nlinarith only [sq_nonneg ((1-s)*a+b)]
  linarith only [h]

theorem final_gap (x eps a0 : ℝ)
    (hm : x ≤ 1/22674816) (he : 0 ≤ eps) (hE : eps ≤ 1/576)
    (hf : 1/648 ≤ a0) :
    1/2592 ≤ a0/2-3*x-(8*eps)^2 := by
  have hh : (eps : ℝ)^2 ≤ (1/576)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hE) (show 0 ≤ 1/576+eps by linarith)]
  nlinarith only [hm,hf,hh]

theorem radius_budgets (r w t eps a : ℝ)
    (hrt : 0 ≤ t) (he : eps ≤ 6*r^2*w)
    (ha : a ≤ 48*r^2*(r+1)^4*w)
    (hw1 : 3456*r^2*w ≤ 1)
    (hw2 : 192*t*r^2*(r+1)^4*w ≤ 1) :
    eps ≤ 1/576 ∧ t*a ≤ 1/4 := by
  constructor
  · linarith only [he,hw1]
  · have h := mul_le_mul_of_nonneg_left ha hrt
    nlinarith only [h,hw2]

theorem root_energy_bound (d E : ℝ) (hd : 0 ≤ d) :
    40*d+14175*E ≤ 28350*(d+E/2) := by linarith

theorem bad_radius_gap (x kappa : ℝ) (hk : 0 < kappa)
    (hx : x*(2*(54+6*kappa)) ≤ 1) :
    1/(2*kappa) ≤ (1-54*x)/kappa-6*x := by
  field_simp [hk.ne']
  nlinarith only [hx]

theorem shifted_energy_lower (x u v d E : ℝ)
    (hx : 0 ≤ x) (hd : 0 ≤ d)
    (hu : u ≤ 2*v+2*d+27*E) :
    3*(1-54*x)*(d+E/2) ≤ 3*(d+E/2-x*u)+6*x*v := by
  have hxu := mul_le_mul_of_nonneg_left hu hx
  have hxd := mul_nonneg hx hd
  nlinarith only [hxu,hxd]

theorem combined_transfer (s x q2 a0 p0 a p gap : ℝ)
    (h0 : gap ≤ a0+p0)
    (hs : 0 ≤ s)
    (h1 : s*a0-6*x*(1-s) ≤ a)
    (h2 : s*p0-q2 ≤ p) :
    s*gap-6*x*(1-s)-q2 ≤ a+p := by
  have h := mul_le_mul_of_nonneg_left h0 hs
  linarith only [h,h1,h2]

theorem good_absorption (g q e tau : ℝ)
    (hg : 0 ≤ g) (ht : tau ≤ 1/432)
    (h : g ≤ q+54*e+216*tau*g) : g ≤ 2*q+108*e := by
  have hh := mul_le_mul_of_nonneg_right ht hg
  nlinarith only [h,hh]

theorem bad_path_receipt (g b q y M R K : ℝ)
    (hM : 0 ≤ M) (hg : g ≤ 2*q+3061800*y)
    (hb : b ≤ 2*M*g+56700*R*K*y) :
    g+b ≤ 2*(1+2*M)*q + 3*(1020600*(1+2*M)+18900*R*K)*y := by
  have hh := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*M by positivity)
  nlinarith only [hg,hb,hh]

theorem conditional_gap_from_energy (x k q y v g : ℝ)
    (hk : 0 < k) (hx : 0 ≤ x) (hm : x ≤ 1/2592) (hq : 0 ≤ q)
    (henergy : 3*(1-54*x)*y-6*x*v ≤ g)
    (hv : v ≤ k*q+3*k*y) :
    ((1-54*x)/k-6*x)*v ≤ g+q := by
  have hk' : 0 ≤ (1-54*x)/k := div_nonneg (by linarith) hk.le
  have h := mul_le_mul_of_nonneg_left hv hk'
  have hiden : ((1-54*x)/k)*(k*q+3*k*y) =
      (1-54*x)*q+3*(1-54*x)*y := by field_simp [hk.ne']
  rw [hiden] at h
  have hqx := mul_nonneg hx hq
  nlinarith only [h,henergy,hqx]

#print axioms shifted_energy_lower
#print axioms combined_transfer
#print axioms good_absorption
#print axioms bad_path_receipt
#print axioms conditional_gap_from_energy
#print axioms shifted_energy
#print axioms shifted_minorization
#print axioms gram_young
#print axioms final_gap
#print axioms radius_budgets
#print axioms root_energy_bound
#print axioms bad_radius_gap
end CurvedPin
