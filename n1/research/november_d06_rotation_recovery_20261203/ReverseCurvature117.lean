import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! Finite noncommutative algebra supporting original reverse curvature.
No analytic or physical hard theorem assumed. -/
namespace D06R117ReverseCurvature

theorem central_edge_cancel {R : Type*} [Ring R] (A B C D : R) (h : A=B) :
    (A+C)-(B+D)=C-D := by rw [h]; noncomm_ring

theorem force_expand {R : Type*} [CommRing R] (v d e M p q : R) :
    (v+d+e)*M*(p+q) =
      v*M*p+v*M*q+d*M*p+d*M*q+e*M*p+e*M*q := by ring

theorem chronological_lower {R : Type*} [Ring R] (D P M C K : R) :
    (-(K*D))*(-P)*M*C = K*(D*P*M*C) := by noncomm_ring

theorem chronological_upper {R : Type*} [Ring R] (D P M C K : R)
    (h : K*P=P*K) :
    M*C*(D*K)*(-P) = -(M*C*D*P*K) := by
  calc
    _=-(M*C*D)*(K*P) := by noncomm_ring
    _=_ := by rw [h]; noncomm_ring

theorem chronological_opposite_lower {R : Type*} [Ring R] (D P M C K L : R) :
    (-(K*D))*M*C*(-(P*L))=K*(D*M*C*P)*L := by noncomm_ring

theorem chronological_opposite_upper {R : Type*} [Ring R] (D P M C K L : R) :
    (-(K*P))*M*C*(D*L)=-(K*(P*M*C*D)*L) := by noncomm_ring

theorem rational_one_side {R : Type*} [Ring R] (D P M A C : R)
    (h : A*C=P*C-C*P) :
    (D*M*(P-A))*C=D*M*C*P := by
  calc
    _=(D*M)*(P*C-A*C) := by noncomm_ring
    _=_ := by rw [h]; noncomm_ring

theorem complete_one_side {R : Type*} [Ring R] (P D f M A C V Vadj : R)
    (hV : V= -P*f+D*P*M+D*M*(P-A))
    (ha : A*C=P*C-C*P)
    (hVadj : C*Vadj=f*C*P+M*C*D*P+P*M*C*D) :
    V*C-C*Vadj= -P*f*C-f*C*P+
      D*P*M*C-M*C*D*P+D*M*C*P-P*M*C*D := by
  rw [hV,hVadj]
  calc
    _= -P*f*C + D*P*M*C + (D*M*(P-A))*C -
       (f*C*P+M*C*D*P+P*M*C*D) := by noncomm_ring
    _=_ := by rw [rational_one_side D P M A C ha]; noncomm_ring

theorem disjoint_contact {R : Type*} [Ring R] (A B D E : R) (h : B*E=E*B) :
    A*B*D*E-A*D*E*B=A*(B*D-D*B)*E := by
  calc
    _=A*B*D*E-(A*D)*(E*B) := by noncomm_ring
    _=A*B*D*E-A*D*B*E := by rw [← h]; noncomm_ring
    _=_ := by noncomm_ring

#print axioms central_edge_cancel
#print axioms force_expand
#print axioms chronological_lower
#print axioms chronological_upper
#print axioms chronological_opposite_lower
#print axioms chronological_opposite_upper
#print axioms rational_one_side
#print axioms complete_one_side
#print axioms disjoint_contact
end D06R117ReverseCurvature
