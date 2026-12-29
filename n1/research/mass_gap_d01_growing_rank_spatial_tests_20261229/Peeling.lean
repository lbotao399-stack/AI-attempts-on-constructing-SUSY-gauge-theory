import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Spatial
set_option maxHeartbeats 1000000

open Finset

variable {ι : Type*} {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The high argument pairs with the uncut discrepancy or with a
retained output. Reconstruct the direct summand before applying any
estimate to the lower-degree coefficient. Signs are in A and C. -/
theorem direct_term (A : E) (C : F → E) (y : F) (b : ℝ)
    (cap : ∀ v, ‖C v‖ ≤ b * ‖v‖) :
    ‖A‖ ≤ ‖A + C y‖ + b * ‖y‖ := by
  have h := norm_sub_le (A+C y) (C y)
  rw [add_sub_cancel_right] at h
  exact h.trans (add_le_add le_rfl (cap y))

theorem one_high [DecidableEq ι] (s : Finset ι) (d : ι)
    (A : E) (C : F → E) (y : F) (z : ι → F) (b : ℝ)
    (cap : ∀ v, ‖C v‖ ≤ b * ‖v‖) :
    (∑ i ∈ s, ‖(if d=i then A else 0) + C (z i)‖) ≤
      ‖A + C y‖ + b * (‖y‖ + ∑ i ∈ s, ‖z i‖) := by
  have t : (∑ i ∈ s, ‖if d=i then A else (0:E)‖) ≤ ‖A‖ := by
    simp only [apply_ite norm, norm_zero, sum_ite_eq]
    split
    · exact le_rfl
    · exact norm_nonneg _
  calc
    _ ≤ ∑ i ∈ s, (‖if d=i then A else (0:E)‖ + b * ‖z i‖) :=
      sum_le_sum fun i _ => (norm_add_le _ _).trans (add_le_add le_rfl (cap _))
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,mul_add,← add_assoc]
      exact add_le_add (t.trans (direct_term _ _ _ _ cap)) le_rfl

/-- Summing over both sharp slots incurs the sum of the high
one-form norms only once. -/
theorem high_variation [DecidableEq ι] (s D : Finset ι)
    (A : ι → E) (C : ι → F → E) (y : F) (z : ι → F) (b : ι → ℝ)
    (cap : ∀ d ∈ D, ∀ v, ‖C d v‖ ≤ b d * ‖v‖) :
    (∑ d ∈ D, ∑ i ∈ s, ‖(if d=i then A d else 0) + C d (z i)‖) ≤
      (∑ d ∈ D, ‖A d + C d y‖) +
       (∑ d ∈ D, b d) * (‖y‖ + ∑ i ∈ s, ‖z i‖) := by
  rw [sum_mul,← sum_add_distrib]
  exact sum_le_sum fun d hd => one_high s d _ _ _ _ _ (cap d hd)

/-- No charge constraint at the kernel is used. -/
theorem restore_zero (s : Finset ι) (v : ι → E) (z y : E)
    (words : z + ∑ i ∈ s, v i = y) :
    ‖z‖ + ∑ i ∈ s, ‖v i‖ ≤ ‖y‖ + 2 * ∑ i ∈ s, ‖v i‖ := by
  have h := norm_sub_le y (∑ i ∈ s, v i)
  rw [← words,add_sub_cancel_right,words] at h
  linarith [norm_sum_le s v]

#print axioms Overlap.Spatial.direct_term
#print axioms Overlap.Spatial.one_high
#print axioms Overlap.Spatial.high_variation
#print axioms Overlap.Spatial.restore_zero

end Overlap.Spatial
