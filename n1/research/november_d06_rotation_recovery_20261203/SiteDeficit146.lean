import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

namespace D06SiteDeficit146
/-- No commutation between the two operators is needed for the shift.
Finite ring identity; the unbounded order and square-root theorem are analytic. -/
theorem shiftedSquare {R : Type*} [Ring R] (e d : R) (h : d*e=e*d) :
    (e-d)*(e-d)=e*e-2*(d*e)+d*d := by
  calc
    (e-d)*(e-d)=e*e-e*d-d*e+d*d := by noncomm_ring
    _=e*e-2*(d*e)+d*d := by rw [←h]; noncomm_ring

theorem scalarRootGuard (x d r : ℝ) (hx : 0≤x) (hd : 0≤d)
    (h : r^2=x^2+d^2) : r≤x+d := by
  by_contra! he
  have hp : 0 < (r-(x+d))*(r+(x+d)) := mul_pos (by linarith) (by linarith)
  nlinarith [mul_nonneg hx hd]

#print axioms shiftedSquare
#print axioms scalarRootGuard
end D06SiteDeficit146
