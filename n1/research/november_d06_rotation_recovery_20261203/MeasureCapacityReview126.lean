import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MeasureCapacityReview126
-- Mixture of M possible common base/envelope laws. No common minorization assumed.
theorem mixture_likelihood (row env others M d : ℚ) (hM : 0 < M)
    (hd : 0 ≤ d) (ho : 0 ≤ others) (h : row ≤ d*env) :
    row ≤ (M*d)*((env+others)/M) := by
  have e : (M*d)*((env+others)/M) = d*(env+others) := by field_simp
  rw [e]
  linarith [mul_nonneg hd ho]

theorem quaternion_count : Nat.choose 7 3 = 35 := by decide
theorem lift_count : 2^5 * Nat.choose 7 3 = 1120 := by decide
-- A center gauge transformation contributes each vertex sign twice around a
-- square; its fundamental plaquette weight, not just the adjoint, is unchanged.
theorem center_square (a b c d : ℚ)
    (ha : a^2=1) (hb : b^2=1) (hc : c^2=1) (hd : d^2=1) :
    (a*b)*(b*c)*(c*d)*(d*a)=1 := by
  calc
    _ = a^2*b^2*c^2*d^2 := by ring
    _ = 1 := by rw [ha,hb,hc,hd]; norm_num
#print axioms mixture_likelihood
#print axioms quaternion_count
#print axioms lift_count
#print axioms center_square
end MeasureCapacityReview126
