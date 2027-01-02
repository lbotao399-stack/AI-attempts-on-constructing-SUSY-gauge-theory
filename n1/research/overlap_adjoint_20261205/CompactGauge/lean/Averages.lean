import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

namespace CompactGauge
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dyadic vacuum vectors with the stress estimate at each pair of scales.
The first index may be shifted by an arbitrary amount before applying this. -/
theorem stress_sum (v : ℕ → E) (C : ℝ) (hC : 0 ≤ C)
    (cross : ∀ i m : ℕ, ⟪v i,v (i+m)⟫_ℝ ≤ C * (1/8 : ℝ)^m)
    (n : ℕ) : ‖∑ i ∈ Finset.range n, v i‖^2 ≤ (9/7 : ℝ) * C * n := by
  have row (k m : ℕ) :
      ⟪∑ i ∈ Finset.range k, v i, v (k+m)⟫_ℝ ≤ C * (1/8 : ℝ)^m / 7 := by
    induction k generalizing m with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, inner_zero_left]
      exact div_nonneg (mul_nonneg hC (pow_nonneg (by norm_num) _)) (by norm_num)
    | succ k ih =>
      rw [Finset.sum_range_succ, inner_add_left, Nat.succ_add, ← Nat.add_succ]
      have prev := ih (m+1)
      have last := cross k (m+1)
      rw [pow_succ] at prev last
      linarith only [prev, last]
  induction n with
  | zero => simp
  | succ n ih =>
    have step := row n 0
    have diag := cross n 0
    rw [Nat.add_zero, real_inner_self_eq_norm_sq, pow_zero, mul_one] at diag
    rw [Nat.add_zero, pow_zero, mul_one] at step
    rw [Finset.sum_range_succ, norm_add_sq_real, Nat.cast_succ]
    linarith only [ih, diag, step]

end CompactGauge
