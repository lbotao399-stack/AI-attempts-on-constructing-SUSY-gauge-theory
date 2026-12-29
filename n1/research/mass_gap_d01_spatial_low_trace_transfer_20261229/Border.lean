import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Trace
set_option maxHeartbeats 1000000

open Matrix

/-- After multiplying on the right by the inverse observation block,
the compulsory rows expose an identity. The error on those columns
drops out even when it is nonzero. Here Z contains the positive
singular blocks and an identity on the plus kernel. -/
theorem restore_observation {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A Z T R : Matrix ι ι ℂ) (K : Matrix ι κ ℂ)
    (P V : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)
    (inv : R * Z = 1)
    (visible : P = fromBlocks (A*Z+T) K (0 : Matrix κ ι ℂ)
       (1 : Matrix κ κ ℂ) * V) :
    P.det = (A + T*R).det * Z.det * V.det := by
  have h : A*Z+T = (A+T*R)*Z := by rw [add_mul,mul_assoc,inv,mul_one]
  rw [visible,h,det_mul,det_fromBlocks_zero₂₁,det_one,mul_one,det_mul]

/-- A selected unperturbed pair multiplies all norms by the same factor.
An arbitrary error is allowed on the two observed rows. -/
theorem perturbed_pair {E : Type*} [NormedAddCommGroup E]
    (x y e : E) (a b : ℝ) (pair : ‖y‖ = a * ‖x‖)
    (small : ‖e‖ ≤ b * ‖x‖) :
    max (a-b) 0 * ‖x‖ ≤ ‖y+e‖ := by
  by_cases h : 0 ≤ a-b
  · rw [max_eq_left h]
    have r := norm_sub_le (y+e) e
    rw [add_sub_cancel_right] at r
    linarith
  rw [max_eq_right (le_of_not_ge h),zero_mul]
  exact norm_nonneg _

/-- Multiply the estimate for the two complex singular values.
Keeping the paired determinant is important even if one cost is zero. -/
theorem paired_minor (x y a b : ℝ)
    (h : max (a-b) 0 ≤ x) (g : max (a-b) 0 ≤ y) :
    (max (a-b) 0)^2 ≤ x * y := by
  have hp : 0 ≤ max (a-b) 0 := le_max_right _ _
  exact (sq _).le.trans (mul_le_mul h g hp (hp.trans h))

#print axioms Overlap.Trace.restore_observation
#print axioms Overlap.Trace.perturbed_pair
#print axioms Overlap.Trace.paired_minor

end Overlap.Trace
