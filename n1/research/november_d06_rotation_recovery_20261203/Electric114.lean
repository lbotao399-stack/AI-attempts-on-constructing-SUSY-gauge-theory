import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite identities for the actual two-sided Wilson electric-clover reduction.
No infinite-dimensional transfer, Haar estimate or continuum theorem is axiomatized. -/
namespace D06R114Electric

theorem two_sided {R : Type*} [Ring R] (d e c : R) (h : d*e=e*d) :
 d*e*c+c*(d*e)+d*c*e+e*c*d =
  2*(d*e*c+c*(d*e))-(d*(e*c-c*e)-(e*c-c*e)*d) := by
  have hh : c*e*d=c*(d*e) := by rw [mul_assoc,←h]
  calc
   d*e*c+c*(d*e)+d*c*e+e*c*d =
    2*(d*e*c+c*(d*e))-(d*e*c-d*c*e-e*c*d+c*(d*e)) := by noncomm_ring
   _ = 2*(d*e*c+c*(d*e))-(d*e*c-d*c*e-e*c*d+c*e*d) := by rw [hh]
   _ = _ := by noncomm_ring

theorem polarised_cut {R : Type*} [Ring R] (j k p q : R)
 (hp : p*k=k*p) (hq : q*k=k*q) :
 k*((p*q)*j+j*(p*q))*k = (p*q)*(k*j*k)+(k*j*k)*(p*q) := by
 have h : (p*q)*k=k*(p*q) := by
  calc
   (p*q)*k=p*(q*k) := by simp [mul_assoc]
   _ = p*(k*q) := by rw [hq]
   _ = (p*k)*q := by simp [mul_assoc]
   _ = k*(p*q) := by rw [hp,mul_assoc]
 calc
  k*((p*q)*j+j*(p*q))*k = (k*(p*q))*j*k+k*j*((p*q)*k) := by noncomm_ring
  _ = (p*q)*(k*j*k)+(k*j*k)*(p*q) := by
   conv_lhs => arg 1; rw [←h]
   conv_lhs => arg 2; rw [h]
   noncomm_ring

theorem same_face_trace (beta t g1 g2 g3 : ℝ) :
 (g1^2 - beta*t/4)+(g2^2-beta*t/4)+(g3^2-beta*t/4)+3*beta*t/4 =
  g1^2+g2^2+g3^2 := by ring

theorem product_drift (vij vi vj : ℝ) (F Fi Fj Fij : ℝ) :
 vij*F+vi*Fj+vj*Fi+Fij - vij*F = vi*Fj+vj*Fi+Fij := by ring

theorem relative_upper {R : Type*} [Ring R] (a b : R) :
 (a+b)^2 + (a-b)^2 - 2*(a+b)*(a-b) = 4*b^2+2*(a*b-b*a) := by simp only [mul_assoc]; noncomm_ring

#print axioms two_sided
#print axioms polarised_cut
#print axioms same_face_trace
#print axioms product_drift
#print axioms relative_upper
end D06R114Electric
