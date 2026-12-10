import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Real.Sqrt

namespace D06R128WardVertexReview

/-- Central secant of a quartic: the trapezoid error contains no quadratic polynomial. -/
theorem chord_quadrature (a b c d e : ℝ) :
    (b+(b+2*c+3*d+4*e))/2 - ((a+b+c+d+e)-a) = d/2+e := by ring

/-- Endpoint factors include radial secant corrections of opposite signs. -/
theorem compensated_chord (p0 p1 u v l : ℝ) :
    ((u-2*l*p0)+(v+2*l*p1))/2+l*(p0-p1) = (u+v)/2 := by ring

/-- The half-plaquette area differs from the full holonomy by a central scalar
in SU(2); this identity uses only its commutator consequence and inversion. -/
theorem exact_ad_remainder {R : Type*} [Ring R] (P Q F X : R)
    (hi : P*Q=1) (hc : P*X-X*P=F*X-X*F) :
    P*X*Q-X-(F*X-X*F)=(F*X-X*F)*(Q-1) := by
  rw [← hc]
  simp only [sub_mul, mul_sub, mul_one, mul_assoc, hi]

/-- The two outgoing clovers at an incoming bond rebase by cyclic rotation, no commutativity. -/
theorem incoming_rebase_1 {G : Type*} [Group G] (a b c d : G) :
    a⁻¹*(b*c*d*a⁻¹)*a=a⁻¹*b*c*d := by group

theorem incoming_rebase_2 {G : Type*} [Group G] (a b c d : G) :
    a⁻¹*(a*b*c*d)*a=b*c*d*a := by group

/-- Exact coefficient of the explicit full compact-field trigonometric example. -/
theorem held_mode_coefficient :
    (-( (-1:ℝ)*2^2+(6^2+10^2-14^2+18^2)/2 )/8) = -16 := by norm_num

#print axioms chord_quadrature
#print axioms compensated_chord
#print axioms exact_ad_remainder
#print axioms incoming_rebase_1
#print axioms incoming_rebase_2
#print axioms held_mode_coefficient
end D06R128WardVertexReview
