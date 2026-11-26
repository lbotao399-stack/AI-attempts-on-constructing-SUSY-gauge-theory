-- SPDX-License-Identifier: Apache-2.0
import YM.OS.Flow

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open OS
open scoped NNReal InnerProductSpace

/-- A positive initial gain in a bounded reflected norm would accumulate at
    every doubling. The zero initial norm is included. -/
private theorem bounded_doubling {d : ℝ≥0 → ℝ} {c R : ℝ} (hc : 0 ≤ c)
    (upper : ∀ u, d u ≤ R) (step : ∀ u, d u ^ 2 ≤ c * d (u+u)) (t : ℝ≥0) :
    d t ≤ c := by
  rcases hc.eq_or_lt with zero | pos
  · have h := step t
    rw [← zero, zero_mul] at h
    nlinarith [sq_nonneg (d t)]
  by_contra! gain
  have doubles (u : ℝ≥0) : 2 * d u - c ≤ d (u+u) := by
    apply (mul_le_mul_iff_right₀ pos).mp
    nlinarith [step u, sq_nonneg (d u - c)]
  have orbit (n : ℕ) : ∃ u, d t + (n : ℝ) * (d t-c) ≤ d u := by
    induction n with
    | zero => exact ⟨t, by simp⟩
    | succ n ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨u+u, ?_⟩
      push_cast
      nlinarith [doubles u, mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
        (sub_nonneg.mpr gain.le)]
  obtain ⟨n, hn⟩ := exists_nat_gt ((R-d t)/(d t-c))
  obtain ⟨u, hu⟩ := orbit n
  have large := (div_lt_iff₀ (sub_pos.mpr gain)).mp hn
  linarith [upper u]

/-- Reconstruct the submitted OS contraction directly on the word space. -/
theorem dyadic_contract {G : Gauge} {L : Register G} {S : Table L} {a : Axis}
    (X : Schwinger S a) (H : S.Hierarchy) (t : ℝ≥0) (p : Voice L a) :
    ‖timed X t p‖ ≤ ‖X.stems p‖ := by
  obtain ⟨R, upper⟩ := enough X H p
  refine bounded_doubling (norm_nonneg _) upper (fun u => ?_) t
  rw [sq_key X, symmetrical X H.translations]
  exact norm_inner_le_norm ..

end YM.OctoberReview
#print axioms YM.OctoberReview.dyadic_contract
