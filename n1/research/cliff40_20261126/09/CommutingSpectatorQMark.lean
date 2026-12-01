import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Ring.Basic

namespace CommutingSpectatorQMark

theorem marked_add {A : Type*} [CommRing A] (theta F qF s qS : A) :
    s*(F+theta*qF+theta*qS*F) =
      s*F+theta*s*qF+theta*(s*qS)*F := by ring

theorem shared_mark {A : Type*} [CommRing A] (theta a b : A)
    (h : theta^2=0) : (1+theta*a)*(1+theta*b)=1+theta*(a+b) := by
  calc
    _ = 1+theta*(a+b)+theta^2*a*b := by ring
    _ = _ := by rw [h]; ring

theorem first_second_quotient {A : Type*} [CommRing A]
    (t v1 v2 p1 p2 : A) (h : t^3=0) :
    (t*v1+t^2*v2)*(1-t*p1+t^2*(p1^2-p2)) =
      t*v1+t^2*(v2-v1*p1) := by
  calc
    _ = t*v1+t^2*(v2-v1*p1) +
      t^3*(v1*(p1^2-p2)-v2*p1+t*v2*(p1^2-p2)) := by ring
    _ = _ := by rw [h]; ring

theorem split_cumulant {A : Type*} [CommRing A]
    (cp ct c p t : A) :
    cp+ct-c*(p+t) = (cp-c*p)+(ct-c*t) := by ring

theorem relative_mark_factor {A : Type*} [CommRing A] (e u v w : A)
    (h : e*u=1) : e*(u*v+u*w)=v+w := by
  calc
    _ = (e*u)*(v+w) := by ring
    _ = _ := by rw [h,one_mul]

#print axioms marked_add
#print axioms shared_mark
#print axioms first_second_quotient
#print axioms split_cumulant
#print axioms relative_mark_factor
end CommutingSpectatorQMark
