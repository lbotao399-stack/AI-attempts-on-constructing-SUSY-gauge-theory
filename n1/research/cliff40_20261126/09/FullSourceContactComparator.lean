import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NoncommRing

namespace FullSourceContactComparator

/-- The source transport identities are matrix/ring identities with
the scalar d central; invertibility of the physical D is unnecessary. -/
theorem mixed_fee {R : Type*} [Ring R] (T1 Ta Da d : R)
    (h : Ta = T1*(1-d*Da)) (hc : T1*d=d*T1) :
    T1-Ta=d*T1*Da := by
  rw [h, mul_sub, mul_one, sub_sub_cancel]
  rw [← mul_assoc, hc]

/-- Original odd cross terms carry minus signs. Abstract x,y,z denote
the full ordered χχ, ηχ, ηη contractions. -/
theorem full_fee (d x y z : ℝ) :
    -(d/2)*(x-y-y-z) = -d*x/2+d*y+d*z/2 := by ring

/-- Full supported source substitution: root in original atom or in
one of two actual source slot labels. -/
theorem two_port_payment (E A B x y z : ℝ)
    (hx : x ≤ E*A^2) (hy : y ≤ E*A*B) (hz : z ≤ E*A*B) :
    x+y+z ≤ E*(A^2+2*A*B) := by nlinarith

theorem one_port_payment (E A B x y : ℝ)
    (hx : x ≤ E*A) (hy : y ≤ E*B) :
    x+y ≤ E*(A+B) := by nlinarith

/-- Independent cross auxiliary pair reproduces the complete old covariance
when the two ordered rectangular products agree. -/
theorem auxiliary_covariance {R : Type*} [Ring R] (G1 Ga X Y d h : R)
    (hG : Ga-G1=d*X) (hXY : X=Y) (hh : h+h=1) :
    Ga - (d*h)*(X+Y) = G1 := by
  have he : (d*h)*(X+Y)=d*X := calc
    _ = (d*h)*X+(d*h)*X := by rw [← hXY, mul_add]
    _ = (d*(h+h))*X := by noncomm_ring
    _ = _ := by rw [hh,mul_one]
  rw [he, ← hG, sub_sub_cancel]

/-- Root matrix lower from a lower singular value and an upper denominator
bound, in squared norm or linear norm scalar reduction. -/
theorem root_ratio (A B C x : ℝ) (_hA : 0 ≤ A) (hB : 0 < B)
    (hC : C ≤ B*x) (hAC : A ≤ C) :
    A/B ≤ x := by
  exact (div_le_iff₀ hB).2 (by simpa [mul_comm] using hAC.trans hC)

theorem root_product (a b n m x y z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hx : a*n ≤ x) (hy : b*m ≤ y) (hz : x*y ≤ z) :
    (a*b)*(n*m) ≤ z := by
  calc
    _ = (a*n)*(b*m) := by ring
    _ ≤ x*y := mul_le_mul hx hy (mul_nonneg hb hm) ((mul_nonneg ha hn).trans hx)
    _ ≤ z := hz

#print axioms mixed_fee
#print axioms full_fee
#print axioms two_port_payment
#print axioms one_port_payment
#print axioms auxiliary_covariance
#print axioms root_ratio
#print axioms root_product
end FullSourceContactComparator
