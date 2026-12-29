import PathVariation
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Overlap.WeakGraph
set_option maxHeartbeats 1000000


open Finset

theorem pivot_factor (n : ℝ) (h : 2 ≤ n) : n/(n^2-1) ≤ 2/n := by
  have a : 0 < n := by linarith
  have b : 0 < n^2-1 := by nlinarith
  rw [div_le_div_iff₀ b a]
  nlinarith

/-- One factor of n for differentiation in addition to the inversion price. -/
theorem gain_eight (n A : ℝ) (hn : 0 < n) :
    n^4 * (A / n) ^ 8 = A^8 * (1 / n^4) := by
  field_simp
  ring

theorem tail_step (x : ℝ) (h : 0 < x) :
    1 / (x+1)^4 ≤ 1 / x^3 - 1 / (x+1)^3 := by
  rw [le_sub_iff_add_le]
  have b : 0 < x + 1 := by linarith
  have e : 1 / (x+1)^4 + 1 / (x+1)^3 = (x+2) / (x+1)^4 := by
    field_simp
    ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [sq_nonneg x, pow_pos h 3]

/-- No uncontrolled estimate at frequencies above the split point. -/
theorem tail_sum (K n : ℕ) (hk : 0 < K) :
    ∑ j ∈ range n, 1 / ((K:ℝ)+j+1)^4 ≤ 1/(K:ℝ)^3 := by
  let f : ℕ → ℝ := fun i => 1 / ((K:ℝ)+i)^3
  have h : ∀ j : ℕ, 1 / ((K:ℝ)+j+1)^4 ≤ f j - f (j+1) := by
    intro j
    have hpos : 0 < (K:ℝ)+j := by positivity
    simpa only [f, Nat.cast_add, Nat.cast_one, ←add_assoc] using tail_step _ hpos
  calc
    _ ≤ ∑ j ∈ range n, (f j - f (j+1)) := sum_le_sum fun j _ => h j
    _ = f 0 - f n := sum_range_sub' f n
    _ ≤ _ := by
      have hn : 0 ≤ f n := by unfold f; positivity
      simpa [f] using sub_le_self (f 0) hn

theorem weighted_tail (K n : ℕ) (hk : 0 < K) (A : ℝ) (q : ℕ → ℝ)
    (h : ∀ j, q j ≤ (A / ((K:ℝ)+j+1)) ^ 8) :
    ∑ j ∈ range n, ((K:ℝ)+j+1)^4 * q j ≤ A^8 * (1/(K:ℝ)^3) := by
  calc
    _ ≤ ∑ j ∈ range n, A^8 * (1/((K:ℝ)+j+1)^4) := by
      refine sum_le_sum fun i _ => ?_
      exact (mul_le_mul_of_nonneg_left (h i)
        (by positivity : 0 ≤ ((K:ℝ)+i+1)^4)).trans_eq (gain_eight _ A (by positivity))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (tail_sum K n hk) (by positivity)

theorem low_sum (K : ℕ) (d : ℝ) (hd : 0 ≤ d) (q : ℕ → ℝ)
    (h : ∀ j, q j ≤ d) :
    ∑ j ∈ range K, ((j:ℝ)+1)^4 * q j ≤ (K:ℝ)^5 * d := by
  calc
    _ ≤ ∑ _ ∈ range K, (K:ℝ)^4 * d := by
      refine sum_le_sum fun i hi => ?_
      have hl : i + 1 ≤ K := mem_range.mp hi
      have hc : (i:ℝ)+1 ≤ K := by exact_mod_cast hl
      exact (mul_le_mul_of_nonneg_left (h i) (by positivity : 0 ≤ ((i:ℝ)+1)^4)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 4) hd)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

#print axioms Overlap.WeakGraph.pivot_factor
#print axioms Overlap.WeakGraph.gain_eight
#print axioms Overlap.WeakGraph.tail_step
#print axioms Overlap.WeakGraph.tail_sum
#print axioms Overlap.WeakGraph.weighted_tail
#print axioms Overlap.WeakGraph.low_sum

end Overlap.WeakGraph
