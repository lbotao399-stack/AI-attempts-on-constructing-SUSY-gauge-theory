import XuGap.LastStep
import XuGap.PointLimit

/-!
# Uniform error on Xu's shrinking intervals

The transfer order is chosen after the polynomial order. Nothing in the
high-energy sum is assumed uniform in the number of intervals.
-/

noncomputable section

open Filter Topology

namespace XuGap

def radius (e : ℝ) (l n : ℕ) : ℝ := 2^(l + 2*n) / e

theorem radius_gap {e : ℝ} (he : 0 < e) (l n : ℕ) :
    radius e l n * (band e n - band e (n+1)) = 2^(l+n)/4 := by
  rw [radius, band_gap, one_div_pow, show l+2*n = l+n+n by omega, pow_add]
  field_simp

theorem radius_fourth (e : ℝ) (l n : ℕ) :
    radius e l n ^ 4 = 2^(4*l+8*n) / e^4 := by
  rw [radius, div_pow, ← pow_mul, show (l+2*n)*4 = 4*l+8*n by omega]

theorem radius_decay {k : ℕ} (hk : 48 ≤ k) (l n : ℕ) :
    (2:ℝ)^(4*l+8*n) / (2^(l+n))^k ≤ (1/2:ℝ)^(44*l+40*n) := by
  rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← pow_add, ← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith [Nat.mul_le_mul_left (l+n) hk]

theorem shrinking_tail {C K e : ℝ} {k : ℕ} (hc : 0 ≤ C) (he : 0 < e)
    (hk : 48 ≤ k) (l n : ℕ) :
    4 * C * radius e l n ^ 4 * (K * e^5 * (K * e^5)) /
      (radius e l n * (band e n - band e (n+1)))^k ≤
        (4 * C * K^2 * 4^k) * (1/2:ℝ)^(44*l+40*n) * e^6 := by
  rw [radius_fourth, radius_gap he, div_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (radius_decay hk l n) (by positivity : 0 ≤ 4*C*K^2*4^k))
    (by positivity : 0 ≤ e^6))
  field_simp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]

end XuGap
