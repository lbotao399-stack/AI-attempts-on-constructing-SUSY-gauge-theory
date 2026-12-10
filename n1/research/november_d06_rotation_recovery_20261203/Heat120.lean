import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite algebra for R120's ordered native log-electric expansion, not
    formal claims about the Wilson trace, heat kernel or physical estimates. -/
namespace D06R120Heat

theorem transport_commutator {A : Type*} [Ring A]
    (L a T : A) (h : L*T=T*L) :
    L*(a*T)-(a*T)*L=(L*a-a*L)*T := by
  rw [sub_mul,mul_assoc a T L,←h]
  noncomm_ring

theorem translated_difference {A : Type*} [Ring A] (a ah R : A)
    (h : R*a=ah*R) : (1-R)*a-a*(1-R)=(a-ah)*R := by
  rw [sub_mul,mul_sub,one_mul,mul_one,h,sub_mul]; noncomm_ring

theorem tensor_order_two {A : Type*} [Ring A] (F a : A) :
    F*(F*a-a*F)-(F*a-a*F)*F = F^2*a - 2*(F*a*F) + a*F^2 := by
  noncomm_ring

theorem commuting_reduces {A : Type*} [Ring A] (a b : A) (h : a*b=b*a) :
    a*b-b*a=0 := by rw [h,sub_self]

theorem paired_factor {A : Type*} [Ring A] (x u v : A) :
    x*u+(-x)*v=x*(u-v) := by noncomm_ring

theorem displacement_le (d k : ℝ) :
    4*((k+d)*(k+d+1)-k*(k+1))=8*k*d+4*d^2+4*d := by ring

theorem radius_two_budget (price L cutoff budget : ℝ)
    (h : price * L + budget ≤ cutoff) :
    price * L - cutoff ≤ -budget := by linarith

theorem positive_mark_cost (a b j : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hj : 0 ≤ j) : 0 ≤ a * (1+a+b+j) := by positivity

#print axioms transport_commutator
#print axioms translated_difference
#print axioms tensor_order_two
#print axioms commuting_reduces
#print axioms paired_factor
#print axioms displacement_le
#print axioms radius_two_budget
#print axioms positive_mark_cost
end D06R120Heat
