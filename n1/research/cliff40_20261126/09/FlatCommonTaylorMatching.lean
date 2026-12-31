import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace Cliff40FlatCommonTaylorMatching

theorem gram_difference {R : Type*} [Ring R]
    (pt qt p q : R) : pt*p-qt*q=(pt-qt)*p+qt*(p-q) := by noncomm_ring

theorem two_envelopes (a p q : ℝ) (ha : 0 ≤ a) (hp : a ≤ p) (hq : a ≤ q) :
    a*a ≤ p*q := calc
  a*a ≤ p*a := mul_le_mul_of_nonneg_right hp ha
  _ ≤ p*q := mul_le_mul_of_nonneg_left hq (ha.trans hp)

theorem resolvent {R : Type*} [Ring R] (A B X Y : R)
    (hX : X*A=1) (hY : B*Y=1) : X-Y= -X*(A-B)*Y := by
  calc
    X-Y = X*(B*Y)-(X*A)*Y := by rw [hX,hY,mul_one,one_mul]
    _ = _ := by noncomm_ring

theorem quadratic_polarization (Qx Qy C Qsum : ℝ)
    (h : Qsum = Qx + Qy + 2*C) : C = (Qsum-Qx-Qy)/2 := by linarith

-- One pair in a skew covariance; odd tag exchange contributes the
-- other sign, hence the two ordered trace terms equal the negative contact.
theorem trace_pair (g a b c d : ℝ) :
    g*(c*b-d*a) - g*(a*d-b*c) = -2*(a*g*d-b*g*c) := by ring

#print axioms gram_difference
#print axioms two_envelopes
#print axioms resolvent
#print axioms quadratic_polarization
#print axioms trace_pair
end Cliff40FlatCommonTaylorMatching
