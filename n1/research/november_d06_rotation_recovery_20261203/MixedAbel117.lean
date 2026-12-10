import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite interval-Abel algebra; no axiom for the native operator or ensemble. -/
namespace D06R117MixedAbel

theorem interval_expansion (u0 u1 v0 v1 x0 x1 : ℝ) :
 u0*v0*x0+u1*v1*x1 =
 u0*(v0-v1)*x0+u0*v1*(x0+x1)+(u1-u0)*v1*x1 := by ring

theorem enlarged_empty_safe (u0 u1 v0 v1 z : ℝ)
 (hu : u0≤u1) (hv : v1≤v0) (hz : 0≤z) :
 0≤(u1-u0)*(v0-v1)*z := by
 exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)) hz

theorem full_expanded_weight (u0 u1 v0 v1 z : ℝ) :
 (u0*(v0-v1)+u0*v1+(u1-u0)*(v0-v1)+(u1-u0)*v1)*z =
 u1*v0*z := by ring

theorem interval_bound_2spin (u0 u1 v0 v1 R a b c d e f : ℝ)
 (hu0 : 0≤u0) (hu : u0≤u1) (hv1 : 0≤v1) (hv : v1≤v0)
 (ha : a≤R*d) (hb : b≤R*e) (hc : c≤R*f) :
 u0*(v0-v1)*a+u0*v1*b+(u1-u0)*v1*c ≤
 R*(u0*(v0-v1)*d+u0*v1*e+(u1-u0)*v1*f) := by
 have ha' := mul_le_mul_of_nonneg_left ha (mul_nonneg hu0 (sub_nonneg.mpr hv))
 have hb' := mul_le_mul_of_nonneg_left hb (mul_nonneg hu0 hv1)
 have hc' := mul_le_mul_of_nonneg_left hc (mul_nonneg (sub_nonneg.mpr hu) hv1)
 linarith only [ha',hb',hc']

theorem combined_exponent (j D d : ℝ) :
 4*(j+d)*D+2*D^2+3*D+4*j*d+2*d^2+3*d =
 4*j*(D+d)+2*(D+d)^2+3*(D+d) := by ring

theorem monotone_exponent (j j' D : ℝ)
 (hj : j≤j') (hD : 0≤D) :
 4*j*D+2*D^2+3*D≤4*j'*D+2*D^2+3*D := by
 have h := mul_le_mul_of_nonneg_right hj hD
 linarith

#print axioms interval_expansion
#print axioms enlarged_empty_safe
#print axioms full_expanded_weight
#print axioms interval_bound_2spin
#print axioms combined_exponent
#print axioms monotone_exponent
end D06R117MixedAbel
