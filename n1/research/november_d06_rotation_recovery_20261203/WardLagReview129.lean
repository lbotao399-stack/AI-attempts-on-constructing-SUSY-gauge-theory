import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Independent R129 transfer bookkeeping. The original signed Ward source and
its positive slab are analytic inputs, not modeled by this finite reduction. -/
namespace D06R129WardLagReview

/-- Fixed-lag positivity may be summed *before* paying the direct row. `n` is
 the actual number of distinct admissible lags; no per-lag independence. -/
theorem lag_average {n : ℕ} {M q B D : ℝ} (C l : Fin n → ℝ)
    (hq : 0 < q) (hn : 0 < n)
    (hband : ∀ t, q * M ≤ C t) (hupper : ∀ t, C t ≤ B + l t)
    (hrow : ∑ t, l t ≤ D) : M ≤ (B + D / (n : ℝ)) / q := by
  have h := calc
    ∑ _t : Fin n, q * M ≤ ∑ t : Fin n, C t := Finset.sum_le_sum fun i _ => hband i
    _ ≤ ∑ t : Fin n, (B + l t) := Finset.sum_le_sum fun i _ => hupper i
    _ = (n : ℝ) * B + ∑ t, l t := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
    _ ≤ (n : ℝ) * B + D := by linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  apply (le_div_iff₀ hq).2
  rw [add_comm B, ← sub_le_iff_le_add, le_div_iff₀ hnr]
  linarith [h, show (M*q-B)*(n:ℝ) = (n:ℝ)*(q*M)-(n:ℝ)*B by ring]

/-- The two terms after choosing T=(β/c)log β have the identical power price;
smaller fixed exponent gains apply relative to β^-1. -/
theorem window_exponent (b θ : ℝ) (hb : 0 < b) :
    b ^ θ * (b ^ (-2 : ℝ) + b ^ (-1 : ℝ) * b ^ (-1 : ℝ)) =
      2 * b ^ (-2 + θ) := by
  have h1 : b ^ (-1 : ℝ) * b ^ (-1 : ℝ) = b ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hb]; norm_num
  have h2 : b ^ θ * b ^ (-2 : ℝ) = b ^ (-2 + θ) := by
    rw [← Real.rpow_add hb]; congr 1; ring
  rw [h1, mul_add, h2]; ring

#print axioms lag_average
#print axioms window_exponent
end D06R129WardLagReview
