import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

namespace Reverse117

-- Finite noncommuting algebra only; scalar 1/2 or 1/4 normalization is
-- cleared in the noncommutative identities.
theorem reverse_projector_difference {R : Type*} [Ring R]
    (pm pp g t ts : R) (hg1 : g * pm = -pm) (hg2 : g * pp = pp)
    (hproj : pm + pp = 1) :
    -(g * ((pm*t+pp*ts)-(pm*ts+pp*t))) = t-ts := by
  calc
    -(g * ((pm*t+pp*ts)-(pm*ts+pp*t))) =
      -(g*pm*t+g*pp*ts-g*pm*ts-g*pp*t) := by noncomm_ring
    _ = -( (-pm)*t+pp*ts-(-pm)*ts-pp*t) := by rw [hg1,hg2]
    _ = (pm+pp)*t-(pm+pp)*ts := by noncomm_ring
    _ = t-ts := by rw [hproj,one_mul,one_mul]

theorem reverse_kinetic_split {R : Type*} [Ring R]
    (B g H Hs nt : R) (hn : nt = -(g*(H-Hs))) :
    B*nt+nt*B = -(B*g*H+g*H*B)+(B*g*Hs+g*Hs*B) := by
  rw [hn]; noncomm_ring

theorem reverse_inner_eom {R : Type*} [Ring R]
    (B g H Ds D : R) (hH : H = Ds-D) (hc : H*g=g*H) :
    -(B*g*H+g*H*B) = -(B*g*Ds+Ds*g*B)+(B*g*D+D*g*B) := by
  calc
    -(B*g*H+g*H*B) = -(B*g*H+H*g*B) := by rw [hc]
    _ = -(B*g*Ds+Ds*g*B)+(B*g*D+D*g*B) := by rw [hH]; noncomm_ring

theorem upper_inner_move {R : Type*} [Ring R] (a b C E K : R)
    (h : K*b=b*K) : a*C*K*b*E = a*C*b*K*E := by
  calc
    a*C*K*b*E = a*C*(K*b)*E := by noncomm_ring
    _ = a*C*(b*K)*E := by rw [h]
    _ = a*C*b*K*E := by noncomm_ring

theorem lower_inner_move {R : Type*} [Ring R] (a b C E K : R)
    (h : a*K=K*a) : C*a*K*E*b = C*K*a*E*b := by
  calc
    C*a*K*E*b = C*(a*K)*E*b := by noncomm_ring
    _ = C*(K*a)*E*b := by rw [h]
    _ = C*K*a*E*b := by noncomm_ring

theorem one_sided_word_conjugation {R : Type*} [Ring R] (l a b C Ci : R)
    (ha : Ci*C=1) :
    l*C*a*b*Ci = l*(C*a*Ci)*(C*b*Ci) := by
  calc
    l*C*a*b*Ci = l*C*a*(Ci*C)*b*Ci := by rw [ha,mul_one]
    _ = l*(C*a*Ci)*(C*b*Ci) := by noncomm_ring

theorem literal_two_word_contact {R : Type*} [Ring R] (l r l' r' g : R)
    (h : r*l'+l'*r=g) :
    (l*r)*(l'*r') = -(l*l'*r*r')+l*g*r' := by
  have hc : r*l'=g-l'*r := eq_sub_of_add_eq h
  calc
    (l*r)*(l'*r') = l*(r*l')*r' := by noncomm_ring
    _ = l*(g-l'*r)*r' := by rw [hc]
    _ = -(l*l'*r*r')+l*g*r' := by noncomm_ring

#print axioms reverse_projector_difference
#print axioms reverse_kinetic_split
#print axioms reverse_inner_eom
#print axioms upper_inner_move
#print axioms lower_inner_move
#print axioms one_sided_word_conjugation
#print axioms literal_two_word_contact

end Reverse117
