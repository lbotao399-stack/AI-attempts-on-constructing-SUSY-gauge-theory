import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact finite algebra supporting native E14 source replacements. No analytic
physical transfer or uniform hard estimate is postulated. -/
namespace D06R116Fermion

theorem diagonal_eom_scaled {R : Type*} [Ring R] (Ds D h : R) :
    2*((Ds-D)*h*(Ds-D)-Ds*h*Ds) =
      (-2*Ds*h+D*h)*D+D*(-2*h*Ds+h*D) := by noncomm_ring

theorem forward_eom {R : Type*} [Ring R] (Ds D L Lq : R) :
    (Ds-D)*L+Lq*(Ds-D)-(Ds*L+Lq*Ds) = -(Lq*D+D*L) := by noncomm_ring

theorem temporal_symmetric_hop {R : Type*} [Ring R]
    (H Hf G Gq h : R) (h1 : Hf=G*H) (h2 : Hf=H*Gq)
    (hh : h=G+Gq) : Hf*H+H*Hf=H*h*H := by
  calc
    Hf*H+H*Hf = (H*Gq)*H+H*(G*H) := by
      conv_lhs => lhs; rw [h2]
      conv_lhs => rhs; rw [h1]
    _ = H*(G+Gq)*H := by noncomm_ring
    _ = H*h*H := by rw [hh]

theorem temporal_bracket_account {R : Type*} [Ring R]
    (P Q F V T U h : R)
    (hFR : F*U+U*F=h) (hVT : V*T+T*V=h) (hPQ : P+Q=1) :
    P*(-(F*T+T*F)+(F*U+U*F))+
        Q*((V*T+T*V)-(V*U+U*V)) =
      h-(P*(F*T+T*F)+Q*(V*U+U*V)) := by
  rw [hFR,hVT]
  calc
    P*(-(F*T+T*F)+h)+Q*(h-(V*U+U*V)) =
        (P+Q)*h-(P*(F*T+T*F)+Q*(V*U+U*V)) := by noncomm_ring
    _ = _ := by rw [hPQ,one_mul]

theorem left_B_pull {R : Type*} [Ring R] (c C b u r : R)
    (h : C*b=r*u*C) : c*C*b=c*r*u*C := by
  calc
    c*C*b = c*(C*b) := by noncomm_ring
    _ = c*(r*u*C) := by rw [h]
    _ = _ := by noncomm_ring

theorem right_B_pull {R : Type*} [Ring R] (c C b w r : R)
    (h : b*C=r*C*w) : b*C*c=r*C*w*c := by
  rw [h]

theorem placement_four_terms {R : Type*} [Ring R]
    (P Q A B C D X : R) :
    P*(A*X+X*B)*Q*(C*X+X*D) =
      P*A*X*Q*C*X + P*A*X*Q*X*D +
      P*X*B*Q*C*X + P*X*B*Q*X*D := by noncomm_ring

theorem endpoint_commutator {R : Type*} [Ring R] (L Rr : R) :
    L*Rr+(Rr*L-L*Rr)=Rr*L := by noncomm_ring

theorem local_row_profile (a b : ℝ) : 2*|a*b|≤a^2+b^2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a|-|b|), sq_abs a, sq_abs b]

theorem flip_bracket_reduce {R : Type*} [Ring R]
    (d C e a b cd c r k : R)
    (hce : C*e = r*cd*C+a*C)
    (hdc : d*C = r*C*c-C*b)
    (hcar : d*cd=k-cd*d)
    (hrd : d*r=r*d) (hrcd : cd*r=r*cd) :
    d*C*e+a*C*b-d*a*C-C*e*b = r*k*C-r*r*cd*C*c := by
  calc
    d*C*e+a*C*b-d*a*C-C*e*b =
      d*(C*e)+a*C*b-d*a*C-(C*e)*b := by noncomm_ring
    _ = d*r*cd*C-r*cd*C*b := by rw [hce]; noncomm_ring
    _ = r*(d*cd)*C-r*cd*C*b := by rw [hrd]; noncomm_ring
    _ = r*k*C-r*cd*(d*C+C*b) := by rw [hcar]; noncomm_ring
    _ = r*k*C-r*cd*r*C*c := by rw [hdc]; noncomm_ring
    _ = _ := by
      calc
        r*k*C-r*cd*r*C*c = r*k*C-r*(cd*r)*C*c := by noncomm_ring
        _ = _ := by rw [hrcd]; noncomm_ring

#print axioms flip_bracket_reduce
#print axioms diagonal_eom_scaled
#print axioms forward_eom
#print axioms temporal_symmetric_hop
#print axioms temporal_bracket_account
#print axioms left_B_pull
#print axioms right_B_pull
#print axioms placement_four_terms
#print axioms endpoint_commutator
#print axioms local_row_profile
end D06R116Fermion
