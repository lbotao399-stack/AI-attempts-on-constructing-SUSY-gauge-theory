import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! Exact finite supporting algebra for actual clock-forward curvature.
No analytic gauge pushforward or physical hard bound is axiomatized. -/
namespace D06R117Curvature

theorem cancel_shared_clover {R : Type*} [Ring R] (past mid1 mid2 future : R) :
    (past+mid1+mid2)-(mid1+mid2+future)=past-future := by noncomm_ring

theorem outer_cut_force {R : Type*} [CommRing R] (g pminus pplus : R) :
    -g*(pminus-pplus) = -g*pminus+pplus*g := by ring

theorem commute_two_cuts {R : Type*} [Ring R] (G P C K L : R)
    (h : G*K=K*G) :
    (G*K)*C*(P*L)=K*(G*C*P)*L := by
  rw [h]
  noncomm_ring

theorem commute_next_cut {R : Type*} [Ring R] (G P C K L : R)
    (h : P*K=K*P) :
    (P*K)*C*(G*L)=K*(P*C*G)*L := by
  rw [h]
  noncomm_ring

theorem exterior_gauss_left {R : Type*} [Ring R] (Pr G Q C P : R)
    (hg : Pr*(G+Q)=0) :
    Pr*(G*C*P)*Pr= -(Pr*(Q*C*P)*Pr) := by
  have h : Pr*G = -(Pr*Q) := by
    have hs : Pr*G+Pr*Q=0 := by simpa [mul_add] using hg
    exact eq_neg_of_add_eq_zero_left hs
  calc
    Pr*(G*C*P)*Pr = (Pr*G)*C*P*Pr := by noncomm_ring
    _ = -(Pr*(Q*C*P)*Pr) := by rw [h]; noncomm_ring

theorem exterior_gauss_right {R : Type*} [Ring R] (Pr G Q C P : R)
    (hg : (G+Q)*Pr=0) :
    Pr*(P*C*G)*Pr= -(Pr*(P*C*Q)*Pr) := by
  have h : G*Pr = -(Q*Pr) := by
    have hs : G*Pr+Q*Pr=0 := by simpa [add_mul] using hg
    exact eq_neg_of_add_eq_zero_left hs
  calc
    Pr*(P*C*G)*Pr=Pr*P*C*(G*Pr) := by noncomm_ring
    _ = -(Pr*(P*C*Q)*Pr) := by rw [h]; noncomm_ring

theorem midpoint_sandwich {R : Type*} [Ring R] (Q P C K : R)
    (hQ : K*Q=Q*K) (hP : P*K=K*P) :
    K*(Q*C*P)*K=Q*(K*C*K)*P := by
  calc
    K*(Q*C*P)*K=(K*Q)*C*(P*K) := by noncomm_ring
    _=Q*(K*C*K)*P := by rw [hQ,hP]; noncomm_ring

theorem mixed_sum {R : Type*} [Ring R] (Q P X : R) (h : P*Q=Q*P) :
    Q*X*P+P*X*Q=(Q*P)*X+X*(Q*P)-(Q*(P*X-X*P)-(P*X-X*P)*Q) := by
  calc
    _=Q*X*P+P*X*Q+X*(Q*P-P*Q) := by rw [h,sub_self,mul_zero,add_zero]
    _=_ := by noncomm_ring

theorem mixed_difference {R : Type*} [Ring R] (Q P X : R) (h : P*Q=Q*P) :
    Q*X*P-P*X*Q=(Q*P)*X-X*(Q*P)-(Q*(P*X-X*P)+(P*X-X*P)*Q) := by
  calc
    _=Q*X*P-P*X*Q+X*(P*Q-Q*P) := by rw [h,sub_self,mul_zero,add_zero]
    _=_ := by noncomm_ring

theorem chronological_two_signs {R : Type*} [Ring R] (P G C K L : R)
    (h : L*G=G*L) :
    (-(K*P))*C*(-(L*G))=K*(P*C*G)*L := by
  rw [h]
  noncomm_ring

theorem curvature_one_side {R : Type*} [Ring R] (Q P M C : R)
    (h : M*C=P*C-C*P) : (Q*(P-M))*C=Q*C*P := by
  calc
    _=Q*(P*C-M*C) := by noncomm_ring
    _=Q*C*P := by rw [h]; noncomm_ring

theorem disjoint_relative_contact {R : Type*} [Ring R] (A B D E : R)
    (h : B*E=E*B) :
    A*B*D*E-A*D*E*B = A*(B*D-D*B)*E := by
  calc
    _=A*B*D*E-(A*D)*(E*B) := by noncomm_ring
    _=A*B*D*E-A*D*B*E := by rw [← h]; noncomm_ring
    _=_ := by noncomm_ring

#print axioms chronological_two_signs
#print axioms curvature_one_side
#print axioms disjoint_relative_contact
#print axioms cancel_shared_clover
#print axioms outer_cut_force
#print axioms commute_two_cuts
#print axioms commute_next_cut
#print axioms exterior_gauss_left
#print axioms exterior_gauss_right
#print axioms midpoint_sandwich
#print axioms mixed_sum
#print axioms mixed_difference
end D06R117Curvature
