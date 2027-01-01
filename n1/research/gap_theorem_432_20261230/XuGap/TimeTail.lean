import XuGap.TimeWindow

/-!
# Rapid decay of the discarded time tails in every C.1 seminorm

Extra time weights absorb all derivative losses before the scale sum.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable (b : ContDiffBump (0 : ℝ)) (f : TimeTest)

def timeTail (K : ℝ) : TimeTest := timeDilate f K - timeLocal b (timeDilate f K)

theorem timeTail_weight {K : ℝ} (hk : 1 ≤ K) (k n : ℕ) :
    K^k * SchwartzMap.seminorm ℂ k n (timeTail b f K) ≤
      K^(n+1) * (SchwartzMap.seminorm ℂ k n f + timeLocalCost b f k n) := by
  have hp := zero_lt_one.trans_le hk
  refine (mul_le_mul_of_nonneg_left
    (map_sub_le_add (SchwartzMap.seminorm ℂ k n) _ _) (pow_nonneg hp.le k)).trans ?_
  rw [mul_add, mul_add]
  exact add_le_add (timeDilate_weight f hk k n) (timeLocal_weight b f hk k n)

theorem timeTail_trade (K : ℝ) (k n r : ℕ) :
    b.rIn ^ r * SchwartzMap.seminorm ℂ k n (timeTail b f K) ≤
      SchwartzMap.seminorm ℂ (r+k) n (timeTail b f K) := by
  have hb := b.rIn_pos
  rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < b.rIn ^ r)]
  have h := apply_nonneg (SchwartzMap.seminorm ℂ (r+k) n) (timeTail b f K)
  apply SchwartzMap.seminorm_le_bound' ℂ _ _ _ (by positivity)
  intro t
  rcases lt_or_ge |t| b.rIn with ht | ht
  · rw [timeTail, timeLocal_inside b _ ht n, norm_zero, mul_zero]
    positivity
  · rw [le_div_iff₀ (by positivity : 0 < b.rIn ^ r)]
    refine le_trans ?_ (SchwartzMap.le_seminorm' ℂ (r+k) n (timeTail b f K) t)
    rw [pow_add, mul_comm _ (b.rIn ^ r), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le ht r) (by positivity))
      (norm_nonneg _)

def timeTailCost (k n d : ℕ) : ℝ :=
  (SchwartzMap.seminorm ℂ (d+(n+1)+k) n f + timeLocalCost b f (d+(n+1)+k) n) /
    b.rIn ^ (d+(n+1))

theorem timeTail_bound {K : ℝ} (hk : 1 ≤ K) (k n d : ℕ) :
    K^d * SchwartzMap.seminorm ℂ k n (timeTail b f K) ≤ timeTailCost b f k n d := by
  have hb := b.rIn_pos
  have hp : 0 < K := zero_lt_one.trans_le hk
  let r := d+(n+1)
  have h := timeTail_weight b f hk (r+k) n
  have hf := apply_nonneg (SchwartzMap.seminorm ℂ (r+k) n) (timeTail b f K)
  have hw := (mul_le_mul_of_nonneg_left (timeTail_trade b f K k n r)
    (pow_nonneg hp.le r)).trans ((mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hk (Nat.le_add_right r k)) hf).trans h)
  unfold timeTailCost
  rw [le_div_iff₀ (by positivity : 0 < b.rIn ^ (d + (n + 1)))]
  apply le_of_mul_le_mul_left _ (pow_pos hp (n+1))
  unfold r at hw
  rw [pow_add] at hw
  exact le_trans (le_of_eq (by ring)) hw

def tailCost (n d : ℕ) : ℝ :=
  timeTailCost b f 0 0 d + timeTailCost b f (volume : Measure ℝ).integrablePower 0 d +
    (timeTailCost b f 0 n d + timeTailCost b f (volume : Measure ℝ).integrablePower n d)

theorem timeTail_cost {K : ℝ} (hk : 1 ≤ K) (n d : ℕ) :
    K^d * blockTest volume (1 : ℝ) n (timeTail b f K) ≤ tailCost b f n d := by
  have hp := zero_lt_one.trans_le hk
  refine (mul_le_mul_of_nonneg_left (block_timeCost _ _) (pow_nonneg hp.le d)).trans ?_
  unfold timeCost smearTest tailCost
  simp only [_root_.add_apply,mul_add]
  exact add_le_add (add_le_add (timeTail_bound _ _ hk _ _ _) (timeTail_bound _ _ hk _ _ _))
    (add_le_add (timeTail_bound _ _ hk _ _ _) (timeTail_bound _ _ hk _ _ _))

theorem tailCost_nonneg (n d : ℕ) : 0 ≤ tailCost b f n d :=
  le_trans (mul_nonneg (pow_nonneg zero_le_one _) (apply_nonneg _ _))
    (timeTail_cost b f le_rfl n d)

end XuGap
