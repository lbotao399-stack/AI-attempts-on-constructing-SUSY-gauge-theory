import Mathlib.Tactic.NoncommRing

namespace D06CompactMass105
variable {R : Type*} [Ring R]

/-- The action variation is the commutator, not zero for a local mass test. -/
theorem localAction (C W K : R) :
    (-C*K)*W + C*W*K = C*(W*K-K*W) := by noncomm_ring

/-- The extra term is absent for a uniform mass that commutes with K. -/
theorem constantAction (C W K : R) (h : W*K=K*W) :
    (-C*K)*W + C*W*K = 0 := by rw [localAction, h, sub_self, mul_zero]

/-- The coefficient of a local source has its full commutator contact. -/
theorem contact (W P K : R) :
    (W+P)*K-K*(W+P) = (W*K-K*W)+(P*K-K*P) := by noncomm_ring

#print axioms localAction
#print axioms constantAction
#print axioms contact
end D06CompactMass105
