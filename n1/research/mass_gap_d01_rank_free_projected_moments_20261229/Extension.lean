import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Moments
set_option maxHeartbeats 1000000

/-!
The new pair is projected away from every old incidence. The
resulting two-slot block is a scalar multiple of the old word,
with no division by the old word. All sums here are on one draw.
-/

variable {ι κ : Type*}

theorem added_pair (s : Finset κ) (x z : κ → ℝ) (w F : ℝ)
    (factor : ∀ j ∈ s, x j ^ 2 = w ^ 2 * z j ^ 2)
    (fresh : F ^ 2 ≤ ∑ j ∈ s, z j ^ 2) :
    F ^ 2 * w ^ 2 ≤ ∑ j ∈ s, x j ^ 2 := by
  rw [mul_comm, Finset.sum_congr rfl factor, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left fresh (sq_nonneg w)

theorem promote_norm (s : Finset ι) (old extra : ι → ℝ) {F P Q : ℝ}
    (norm : P ^ 2 = ∑ i ∈ s, old i ^ 2)
    (agg : ∑ i ∈ s, extra i ≤ Q ^ 2)
    (lower : ∀ i ∈ s, F ^ 2 * old i ^ 2 ≤ extra i)
    (pos : 0 ≤ Q) :
    F * P ≤ Q := by
  have h := (Finset.sum_le_sum lower).trans agg
  rw [← Finset.mul_sum, ← norm, ← mul_pow] at h
  by_contra! hh
  nlinarith

/-- Ordering the new plus and minus arguments last avoids factorials.
    Each step uses only ordinary separated words at the next order. -/
theorem repeated_promotion (P : ℕ → ℝ) (n : ℕ) {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (step : ∀ k < n, B * P k ≤ C * P (k+1)) :
    B ^ n * P 0 ≤ C ^ n * P n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun k hk ↦ step k (Nat.lt_succ_of_lt hk))
    have left := mul_le_mul_of_nonneg_left prev hB
    have right := mul_le_mul_of_nonneg_left (step n (by omega)) (pow_nonneg hC n)
    rw [pow_succ, pow_succ]
    linarith

theorem domain_cost {R L k B H D ν r l : ℝ}
    (hH : 0 ≤ H) (hr : 0 ≤ r) (hl : 0 ≤ l)
    (cells : 0 ≤ L) (size : k ≤ R)
    (rb : R = r ^ 2) (lb : L = l ^ 2)
    (budget : B ^ 2 ≤ H ^ 2 * (L * (R + k)))
    (ratio : 64 * H ≤ ν ^ 4 * D) :
    B ≤ l * (ν ^ 4 * D * r / 32) := by
  have loss := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left size cells) (sq_nonneg H)
  have b : B ^ 2 ≤ (2 * H * l * r) ^ 2 := by
    rw [lb, rb] at budget loss
    linarith [sq_nonneg (H * l * r)]
  have hp : 0 ≤ 2 * H * l * r := by positivity
  have bound : B ≤ 2 * H * l * r := by nlinarith
  have h := mul_le_mul_of_nonneg_right ratio (mul_nonneg hl hr)
  linarith

#print axioms Overlap.Moments.added_pair
#print axioms Overlap.Moments.promote_norm
#print axioms Overlap.Moments.repeated_promotion
#print axioms Overlap.Moments.domain_cost

end Overlap.Moments
