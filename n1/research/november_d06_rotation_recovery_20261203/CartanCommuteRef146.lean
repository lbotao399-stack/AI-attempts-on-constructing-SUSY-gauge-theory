import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace D06CartanCommuteRef146

/-- The exact graded Cartan reordering on degree-one input P, before invoking smooth Killing commutation.
d = exterior, j = adjoint, i = insertion. No dimension or grading beyond i*j*P=0 is
needed for this algebraic check. -/
theorem cartanReorder {A : Type*} [Ring A] (i d j P : A)
    (hc : (d*i+i*d)*j = j*(d*i+i*d)) (hz : i*j*P=0) :
    (i*(d*j+j*d)-j*d*i)*P = ((i*j+j*i)*d)*P := by
  have e : (i*(d*j+j*d)-j*d*i)*P - ((i*j+j*i)*d)*P =
      ((d*i+i*d)*j-j*(d*i+i*d))*P - d*(i*j*P) := by noncomm_ring
  rw [hc, sub_self, zero_mul, hz, mul_zero, sub_self] at e
  exact sub_eq_zero.mp e

/-- All-sector site coercivity from a good-fiber singular-value estimate and
a scalar cutoff estimate. Inputs represent integrated squared norms. -/
theorem siteAbsorb (n good bad k v tail : ℝ)
    (hs : n = good + bad) (hg : good ≤ v) (hb : bad ≤ k + tail*n)
    (hp : tail*n ≤ n/2) : n ≤ 2*(v+k) := by linarith

/-- The optimized two powers of the pinning length, writing β=b⁶, L=l³ and ℓ=b³l².
This checks exponents, not the field-theoretic coercivity premise. -/
theorem siteBalance (b l : ℝ) :
    ((b^6)^3*l^8) * ((b^6)*(b^3*l^2)^4) =
      ((b^6)^3*l^8)^2 := by ring

/-- Orientation of two-slot second and first angular moments on a common shortest-lift core. -/
theorem momentSigns (a b r : ℝ) (h : a-b=r) :
    a^2-b^2=r*(a+b) ∧ a^3-b^3=r*(a^2+a*b+b^2) := by
  subst r
  constructor <;> ring

#print axioms cartanReorder
#print axioms siteAbsorb
#print axioms siteBalance
#print axioms momentSigns
end D06CartanCommuteRef146
