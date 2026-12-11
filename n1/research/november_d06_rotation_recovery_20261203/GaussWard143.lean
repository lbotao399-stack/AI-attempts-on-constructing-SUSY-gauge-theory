import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D06GaussWard143
section NC
variable {R : Type*} [Ring R]

/-- Left inverse of the penalized equation acts identically on a horizontal forced solution,
with no commutation between the bare operator and the penalty. -/
theorem penaltyFixes (F B C V w b : R)
    (hF : F*(B+C*V)=1) (hV : V*w=0) (hw : B*w=b) : F*b=w := by
  have h : (B+C*V)*w=b := by rw [add_mul,mul_assoc,hV,mul_zero,add_zero,hw]
  rw [←h,←mul_assoc,hF,one_mul]

/-- Discrete covariant divergence of an anchored infinitesimal source slope. -/
theorem slopeWard (V₀ V₁ w₀ w₁ err : R)
    (h : V₀*w₁+V₁*w₀=err) : V₀*w₁=err-V₁*w₀ := by
  rw [←h,add_sub_cancel_right]

/-- Only one projected left/right difference at a time is paid; P not commuted
through the actual curvature. -/
theorem contactDifference (x y p c : R) :
    x*c*y-(x*p)*c*(p*y) = (x-x*p)*c*y+(x*p)*c*(y-p*y) := by
  noncomm_ring

/-- The exactly horizontal cyclic vector is not a claim that the whole kernel
is reducing for a generic selfadjoint operator. -/
theorem constrainedIterate (V F C w : R) (h : V*(F*w)=0) :
    (C*V)*(F*w)=0 := by rw [mul_assoc,h,mul_zero]
end NC

theorem spectralGate (energy penalty drag scale normx : ℝ)
    (h1 : penalty*drag≤energy) (h2 : energy≤scale*normx)
    (hp : 0<penalty) : drag ≤ scale*normx/penalty := by
  apply (le_div_iff₀ hp).2
  linarith [mul_comm penalty drag]

theorem selectedExponent (η : ℚ) :
    (3/2:ℚ)*(-6-15/48-2*η)+6+15/16+5/2 = -1/32-3*η := by ring

theorem gridMargin : (1:ℚ)-(4/3)/2=1/3 ∧ (1:ℚ)-(2/3)/2=2/3 := by norm_num

#print axioms penaltyFixes
#print axioms slopeWard
#print axioms contactDifference
#print axioms constrainedIterate
#print axioms spectralGate
#print axioms selectedExponent
#print axioms gridMargin
end D06GaussWard143
