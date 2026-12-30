import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-!
# Exact identities for the two spectral projections

P denotes the moving low projection, F the flat projection. These are
ring identities and require neither a chosen basis nor simple eigenvalues.
-/
namespace RoughHarmonic
variable {R : Type*} [Ring R]

def bridge (P F : R) : R := P * F + (1-P) * (1-F)

theorem bridge_defect (P F : R) (hf : F * F = F) :
    bridge P F - 1 = (P-F) * (F+F-1) := by
  unfold bridge
  noncomm_ring [hf]

theorem bridge_low (P F : R) (hp : P * P = P) (hf : F * F = F) :
    P * bridge P F = bridge P F * F := by
  have h₁ : P * (1-P) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  have h₂ : (1-F) * F = 0 := by rw [sub_mul, one_mul, hf, sub_self]
  unfold bridge
  rw [mul_add, add_mul, ← mul_assoc P P, hp, ← mul_assoc P (1-P), h₁,
    zero_mul, mul_assoc P F F, hf, mul_assoc (1-P) (1-F), h₂, mul_zero]

theorem bridge_high (P F : R) (hp : P * P = P) (hf : F * F = F) :
    (1-P) * bridge P F = bridge P F * (1-F) := by
  rw [sub_mul, one_mul, mul_sub, mul_one, bridge_low P F hp hf]

/-- Moving the high block costs a commutator with the *flat* projection. -/
theorem bridge_commutator (A P F : R) (hc : A * P = P * A) :
    A * bridge P F - bridge P F * A = (P+P-1) * (A*F - F*A) := by
  have hc' : A * (1-P) = (1-P) * A := by rw [mul_sub, sub_mul, one_mul, mul_one, hc]
  unfold bridge
  rw [mul_add, ← mul_assoc A P, hc, ← mul_assoc A (1-P), hc']
  noncomm_ring

theorem similarity_error (A P F Z : R) (hc : A * P = P * A) (hz : Z * bridge P F = 1) :
    Z * A * bridge P F - A = Z * (P+P-1) * (A*F - F*A) := by
  rw [mul_assoc Z (P+P-1), ← bridge_commutator A P F hc, mul_sub,
    ← mul_assoc Z (bridge P F), hz, one_mul, mul_assoc Z A]

/-- Remove the free operator before estimating the two off-block legs. -/
theorem free_cancels (A B F : R) (hc : B * F = F * B) :
    A * F - F * A = (A-B)*F - F*(A-B) := by
  rw [sub_mul, mul_sub, hc]
  abel

/-- Right factor for the inverse perturbed by E. No invertibility on
the discarded space is used when R is a corner algebra. -/
theorem right_resolvent (K E G T : R) (hg : K*G = 1) (ht : (1+E*G)*T = 1) :
    (K+E)*(G*T) = 1 := by
  rw [← mul_assoc, add_mul, hg, ht]

theorem resolvent_defect (K E G X : R) (hg : K*G = 1) (hx : X*(K+E) = 1) :
    X-G = -(X*E*G) := by
  have h : X + X*E*G = G := by
    calc
      _ = X*(K+E)*G := by rw [mul_assoc X (K+E), add_mul, hg, mul_add, mul_one, mul_assoc X E]
      _ = _ := by rw [hx, one_mul]
  calc
    _ = X - (X + X*E*G) := congrArg (fun y => X-y) h.symm
    _ = _ := by abel

end RoughHarmonic

#print axioms RoughHarmonic.bridge_defect
#print axioms RoughHarmonic.bridge_low
#print axioms RoughHarmonic.bridge_high
#print axioms RoughHarmonic.bridge_commutator
#print axioms RoughHarmonic.similarity_error
#print axioms RoughHarmonic.free_cancels
#print axioms RoughHarmonic.right_resolvent
#print axioms RoughHarmonic.resolvent_defect
