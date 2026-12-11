import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

namespace D06AnalyticFrame146
/-- Kernel-kernel part of the derivative of B*B is identically zero.
Adjoints are formal ring entries; no eigenvector derivative. -/
theorem kernelDerivative {R : Type*} [Ring R] (p b bt db dbt : R)
    (hb : b*p=0) (hbt : p*bt=0) :
    p*(dbt*b+bt*db)*p=0 := by
  calc
    p*(dbt*b+bt*db)*p=(p*dbt)*(b*p)+(p*bt)*(db*p) := by noncomm_ring
    _=0 := by simp [hb,hbt]

/-- The analytic frame with its sharp dual is an exact isometry. -/
theorem polarFrame {R : Type*} [Ring R] (s p i it : R)
    (h : s*(it*(p*p)*i)*s=1) :
    (s*it*p)*(p*i*s)=1 := by
  calc
    (s*it*p)*(p*i*s)=s*(it*(p*p)*i)*s := by noncomm_ring
    _=1 := h

/-- Grid oversampling only when bandwidth over N really is small. -/
theorem absorbSampling (x g q : ℝ) (hx : 0 ≤ x) (hq : q ≤ 1/2)
    (h : x ≤ g+q*x) : x ≤ 2*g := by
  nlinarith [mul_le_mul_of_nonneg_right hq hx]

/-- A zero annihilator kills the penalty only on a touching leg. -/
theorem penaltyLeg {R : Type*} [Ring R] (a v vs w : R)
    (h : v*w=0) : a*vs*v*w=0 := by
  calc
    a*vs*v*w=(a*vs)*(v*w) := by noncomm_ring
    _=0 := by rw [h,mul_zero]

/-- If the nonzero eigenvalues are at least g, the mixed divided
difference of p_n minus its exact kernel projector costs epsilon/g. -/
theorem dividedGuard (g x e p : ℝ) (hg : 0 < g) (hx : g ≤ x)
    (he : 0 ≤ e) (hp : p ≤ e) : p/x ≤ e/g := by
  have xp : 0<x := lt_of_lt_of_le hg hx
  calc
    p/x ≤ e/x := div_le_div_of_nonneg_right hp (le_of_lt xp)
    _ ≤ e/g := by
      apply (div_le_div_iff₀ xp hg).2
      nlinarith [mul_le_mul_of_nonneg_left hx he]

#print axioms kernelDerivative
#print axioms polarFrame
#print axioms absorbSampling
#print axioms penaltyLeg
#print axioms dividedGuard
end D06AnalyticFrame146
