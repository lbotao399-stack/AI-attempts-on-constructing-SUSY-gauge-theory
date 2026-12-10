import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open scoped BigOperators
namespace D06R129LiftScore
/-- Exact twice-iterated resolvent, requiring only the two ordered inverse identities. -/
theorem twice_resolvent {R : Type*} [Ring R] (G P d : R)
    (h1 : G-P=d*P*G) (h2 : G-P=d*G*P) (hc : P*d=d*P) :
    G=P+d*P*P+d*d*P*G*P := by
  calc
    G = P+d*P*G := by rw [← h1]; noncomm_ring
    _ = P+d*P*(P+d*G*P) := by
      have hg : G=P+d*G*P := by rw [← h2]; noncomm_ring
      conv_lhs => arg 2; arg 2; rw [hg]
    _ = _ := by
      calc
        _ = P+d*P*P+d*P*d*G*P := by noncomm_ring
        _ = P+d*P*P+d*(P*d)*G*P := by noncomm_ring
        _ = _ := by rw [hc]; noncomm_ring

theorem row_quadratic (a b k : ℝ) (hk : 0 ≤ k) :
    k*a*b ≤ k*(a^2+b^2)/2 := by
  nlinarith [mul_nonneg hk (sq_nonneg (a-b))]

theorem abs_row_quadratic (a b k : ℝ) (hk : 0 ≤ k) :
    k*|a*b| ≤ k*(a^2+b^2)/2 := by
  rw [abs_mul]
  have h := row_quadratic |a| |b| k hk
  simpa [sq_abs, mul_assoc] using h

theorem sparse_kernel_pair (a b k C : ℝ) (hk : k≤C) :
    k*|a*b| ≤ C*|a*b| :=
  mul_le_mul_of_nonneg_right hk (abs_nonneg _)

#print axioms twice_resolvent
#print axioms row_quadratic
#print axioms abs_row_quadratic
#print axioms sparse_kernel_pair
end D06R129LiftScore
