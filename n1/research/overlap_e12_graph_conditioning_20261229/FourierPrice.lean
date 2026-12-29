import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Overlap.GraphCondition
set_option maxHeartbeats 1000000


open Finset

/-- The low frequency price counts tuples, entries, dimensions and test derivatives. -/
theorem dimensions (n : ℝ) (m r : ℕ) :
    n^m * n^(2*m) * n^m * n^r = n^(4*m+r) := by
  rw [← pow_add, ← pow_add, ← pow_add]
  congr 1
  omega

theorem low_frequency (K D : ℕ) (v : ℕ → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (h : ∀ i ∈ range K, v i ≤ (i:ℝ)^D * δ) :
    ∑ i ∈ range K, v i ≤ (K:ℝ)^(D+1)*δ := by
  calc
    _ ≤ ∑ _ ∈ range K, (K:ℝ)^D * δ := by
      refine sum_le_sum (fun i hi => (h i hi).trans ?_)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (mem_range.mp hi).le) _) hδ
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, pow_succ]; ring

theorem three_gap (n : ℝ) (hn : 0 < n) (D : ℕ) :
    n^D * (n^(D+3))⁻¹ = (n^3)⁻¹ := by
  rw [pow_add, mul_inv_rev]
  field_simp
  ring

theorem truncation_balance (n : ℝ) (hn : 0 < n) (L : ℕ) :
    n^(6*L) * (n^(2*(4*L)))⁻¹ ≤ (n^L)⁻¹ ∨ n < 1 := by
  by_cases h : 1 ≤ n
  · left
    rw [show 2*(4*L) = 6*L+2*L by omega, pow_add, mul_inv_rev,
        mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hn.ne'), mul_one]
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ h (show L ≤ 2*L by omega))
  · exact Or.inr (lt_of_not_ge h)

/-- Bounds all finite tails, with no integral comparison needed. -/
theorem telescope (x : ℝ) (hx : 0 < x) :
    ((x+1)^3)⁻¹ ≤ (x^2)⁻¹ / 2 - ((x+1)^2)⁻¹ / 2 := by
  rw [← sub_nonneg]
  have h : (x^2)⁻¹ / 2 - ((x+1)^2)⁻¹ / 2 - ((x+1)^3)⁻¹ =
      (3*x+1)/(2*x^2*(x+1)^3) := by
    field_simp
    ring
  rw [h]
  positivity

theorem tail (K m : ℕ) (hk : 0 < K) :
    ∑ i ∈ range m, (((K:ℝ) + i + 1)^3)⁻¹ ≤ ((K:ℝ)^2)⁻¹ / 2 := by
  let f (i : ℕ) := (((K:ℝ)+i)^2)⁻¹ / 2
  calc
    _ ≤ ∑ i ∈ range m, (f i - f (i+1)) := by
      apply sum_le_sum
      intro i _
      simpa only [f, Nat.cast_add, Nat.cast_one, ← add_assoc] using
        telescope ((K:ℝ)+i) (by positivity)
    _ = f 0 - f m := sum_range_sub' f m
    _ ≤ _ := by
      simp only [f, Nat.cast_zero, add_zero]
      exact sub_le_self _ (by positivity)

#print axioms Overlap.GraphCondition.dimensions
#print axioms Overlap.GraphCondition.low_frequency
#print axioms Overlap.GraphCondition.three_gap
#print axioms Overlap.GraphCondition.truncation_balance
#print axioms Overlap.GraphCondition.telescope
#print axioms Overlap.GraphCondition.tail

end Overlap.GraphCondition
