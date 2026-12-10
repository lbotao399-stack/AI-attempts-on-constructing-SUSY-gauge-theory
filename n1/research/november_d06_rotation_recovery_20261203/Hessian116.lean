import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite algebra supporting the site Hessian/core-domain argument and
rectangular bandwidth comparison. Analytic transfer and the pole argument
are not axiomatized. -/
namespace D06R116Hessian

theorem rank_two (κ a b c s t : ℝ) :
 (1-κ*c*t)*(1-κ*c*s)-(-κ*a*s)*(-κ*b*t)
 = 1-κ*c*(s+t)+κ^2*(c^2-a*b)*s*t := by ring

theorem determinant_cartan (κ a b c q : ℝ) :
 1-2*κ*c*(q+1)+2*κ^2*(c^2-a*b)*(1+q) =
 (1-2*κ*c-2*κ^2*(a*b-c^2))-(2*κ*c+2*κ^2*(a*b-c^2))*q := by ring

theorem cartan_slope (κ a b c : ℝ) (hk : 0<κ) (hc : 0<c)
 (hab : 0<a*b-c^2) : 0<2*κ*c+4*κ^2*(a*b-c^2) := by positivity

theorem cartan_root (A B : ℝ) (hB : 0<B) (h : B<A) : 1<A/B := by
 exact (lt_div_iff₀ hB).2 (by simpa using h)

theorem relative_hessian {R : Type*} [Ring R] (a ad e ed : R) :
 a*(e+ed)+(e+ed)*ad = a*e+ad*ed+a*ed+e*ad+(ed*ad-ad*ed) := by noncomm_ring

theorem relative_hessian_first {R : Type*} [Ring R] (d e c j k : R)
 (hjk : j*k=1) (hkj : k*j=1) :
 k*(d*(e*c-c*e)-(e*c-c*e)*d)*k =
 (k*d*j)*(k*(e*c-c*e)*k) - (k*(e*c-c*e)*k)*(j*d*k) := by
 calc
  _ = k*d*(e*c-c*e)*k-k*(e*c-c*e)*d*k := by noncomm_ring
  _ = k*d*(j*k)*(e*c-c*e)*k-k*(e*c-c*e)*(k*j)*d*k := by rw [hjk,hkj]; simp
  _ = _ := by noncomm_ring

theorem rectangle_abel (a0 a1 b0 b1 x00 x01 x10 x11 : ℝ) :
 a0*b0*x00+a0*b1*x01+a1*b0*x10+a1*b1*x11 =
 a0*b0*(x00+x01+x10+x11)+a0*(b1-b0)*(x01+x11)
 +(a1-a0)*b0*(x10+x11)+(a1-a0)*(b1-b0)*x11 := by ring

theorem rectangle_shift_bound (a0 a1 b0 b1 L r00 r01 r10 r11 s00 s01 s10 s11 : ℝ)
 (ha0 : 0≤a0) (ha1 : a0≤a1) (hb0 : 0≤b0) (hb1 : b0≤b1)
 (h00 : r00≤L*s00) (h01 : r01≤L*s01) (h10 : r10≤L*s10) (h11 : r11≤L*s11) :
 a0*b0*r00+a0*(b1-b0)*r01+(a1-a0)*b0*r10+(a1-a0)*(b1-b0)*r11 ≤
 L*(a0*b0*s00+a0*(b1-b0)*s01+(a1-a0)*b0*s10+(a1-a0)*(b1-b0)*s11) := by
 have h₁ := mul_le_mul_of_nonneg_left h00 (mul_nonneg ha0 hb0)
 have h₂ := mul_le_mul_of_nonneg_left h01 (mul_nonneg ha0 (sub_nonneg.mpr hb1))
 have h₃ := mul_le_mul_of_nonneg_left h10 (mul_nonneg (sub_nonneg.mpr ha1) hb0)
 have h₄ := mul_le_mul_of_nonneg_left h11 (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1))
 linarith only [h₁,h₂,h₃,h₄]

theorem spectral_commutator_difference (q w xx yy : ℝ) :
 w*(xx-q*yy)-w*(q*xx-yy) = w*(1-q)*(xx+yy) := by ring

theorem spectral_budget_nonnegative (q w xx yy : ℝ) (hq : q≤1)
 (hw : 0≤w) (hx : 0≤xx) (hy : 0≤yy) : 0≤w*(1-q)*(xx+yy) := by
 exact mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hq)) (add_nonneg hx hy)

theorem scaled_hermitian_pair (r x y : ℝ) (hr0 : 0≤r) (hr1 : r≤1) :
 (r*x+y)^2 ≤ 2*(x^2+y^2) := by
 have hrr : r^2≤1 := by nlinarith
 have hxx := mul_le_mul_of_nonneg_right hrr (sq_nonneg x)
 nlinarith [sq_nonneg (r*x-y)]

theorem spectral_contact {R : Type*} [Ring R] (a ad h : R) :
 a*h+h*ad - h*(a+ad) = a*h-h*a := by noncomm_ring

theorem one_side_contact {R : Type*} [Ring R] (a b c d : R) (hdb : d*b=b*d) :
 a*c+a*d+c*b+d*b-(a+b)*(c+d) = c*b-b*c := by rw [hdb]; noncomm_ring

#print axioms rank_two
#print axioms determinant_cartan
#print axioms cartan_slope
#print axioms cartan_root
#print axioms relative_hessian
#print axioms relative_hessian_first
#print axioms rectangle_abel
#print axioms rectangle_shift_bound
#print axioms spectral_commutator_difference
#print axioms spectral_budget_nonnegative
#print axioms scaled_hermitian_pair
#print axioms spectral_contact
#print axioms one_side_contact
end D06R116Hessian
