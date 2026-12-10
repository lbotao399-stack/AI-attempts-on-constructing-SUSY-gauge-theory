import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-! Finite ordered identities for the original spatial curvature force.
The continuum/transfer/R116 hard estimate is not axiomatized. -/
namespace D06R117SpatialCurvature

theorem chronological_force {R : Type*} [Ring R] (K C Kp D M G : R)
 (h : M*C=C*M) :
 -((-K*D)*M*C*Kp + K*M*C*(D*Kp) + K*G*C*Kp) =
 K*((D*M)*C-C*M*D-G*C)*Kp := by
 calc
  _ = K*(D*M*C-M*C*D-G*C)*Kp := by noncomm_ring
  _ = _ := by rw [h]

theorem split_scalar {R : Type*} [Ring R] (D M C g : R) (h : g*C=C*g) :
 (D*M-g)*C + C*(-M*D-g) = D*M*C-C*M*D-g*C-g*C := by
 calc
  _ = D*M*C-C*M*D-g*C-C*g := by noncomm_ring
  _ = _ := by rw [← h]

theorem four_placements {R : Type*} [Ring R] (a b c d : R)
 (hdb : d*b=b*d) :
 a*c+a*d+c*b+d*b-(a+b)*(c+d)=c*b-b*c := by
 rw [hdb]; noncomm_ring

theorem mixed_contact {R : Type*} [Ring R] (a b h : R) :
 a*h+h*b-h*(a+b)=a*h-h*a := by noncomm_ring

theorem relative_mixed {R : Type*} [Ring R] (V Y J Ji : R)
 (hj : J*Ji=1) :
 Ji*(V*Y)=(Ji*V*J)*(Ji*Y) := by
 calc
  _ = Ji*V*(J*Ji)*Y := by rw [hj]; simp; noncomm_ring
  _ = _ := by noncomm_ring

#print axioms chronological_force
#print axioms split_scalar
#print axioms four_placements
#print axioms mixed_contact
#print axioms relative_mixed
end D06R117SpatialCurvature
