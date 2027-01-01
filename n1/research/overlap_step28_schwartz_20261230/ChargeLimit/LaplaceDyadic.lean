import ChargeLimit.LaplaceHeat

/-! Dyadic iteration bounded by the mass of a single Haar ball at the Gaussian scale. Constants depend on the fixed period. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace

open Haar (Links law)
open Force (chord)
open TreeHaar (Free fill read)
variable {E : Type} [Fintype E] {N : ℕ+} {r R : ℝ} {F G : Links E}

variable {V : GaugeField N} {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

def factor (N : ℕ+) := (2 * radius N + 1) ^ dim (Free N)

lemma factor_ge (N : ℕ+) : 1 ≤ factor N :=
  one_le_pow₀ (by linarith [radius_pos N])

lemma factor_pos (N : ℕ+) : 0 < factor N := one_pos.trans_le (factor_ge N)

lemma vol_nonneg (E : Type) [Fintype E] (r : ℝ) : 0 ≤ volumeAt E r :=
  ENNReal.toReal_nonneg

lemma vol_mono (E : Type) [Fintype E] {r s : ℝ} (h : r ≤ s) :
    volumeAt E r ≤ volumeAt E s :=
  measureReal_mono (preimage_mono (ball_subset_ball h))

lemma discount (N : ℕ+) :
    Real.exp (-scale N) * (2 * 5 ^ dim (Free N)) ≤ 1 := by
  change Real.exp (-scale N) * scale N ≤ _
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
  linarith [Real.add_one_le_exp (scale N)]

lemma step (N : ℕ+) (hb : 0 < β) (hr : 0 < r) (hs : β * r^2 = 1)
    (ih : bulk N (β/4) ≤ 2 * factor N * volumeAt (Free N) (2*r)) :
    bulk N β ≤ 2 * factor N * volumeAt (Free N) r := by
  have h1 : volumeAt (Free N) (radius N*r) ≤ factor N * volumeAt (Free N) r :=
    doubling _ hr (radius_pos N)
  have h2 := doubling (Free N) hr (show (0:ℝ) < 2 by norm_num)
  norm_num at h2
  have hf := factor_pos N
  have hv := vol_nonneg (Free N) r
  have h3 := ih.trans (mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * factor N by positivity))
  apply (split N hb hr hs).trans
  apply (add_le_add h1 (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)).trans
  have h := mul_le_mul_of_nonneg_right (discount N) (mul_nonneg hf.le hv)
  linarith only [h]

theorem dyadic (N : ℕ+) (hb : 0 < β) (hr : 0 < r) (hs : β * r^2 = 1) :
    bulk N β ≤ 2 * factor N * volumeAt (Free N) r := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (3/r) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ hr] at hn
  induction n generalizing β r with
  | zero =>
    rw [pow_zero,one_mul] at hn
    have h := vol_mono (Free N) hn.le
    rw [full] at h
    exact (bulk_le N hb.le).trans (one_le_mul_of_one_le_of_one_le
      (by linarith [factor_ge N]) h)
  | succ n ih =>
    rw [pow_succ,mul_assoc] at hn
    exact step N hb hr hs (ih (by positivity) (by positivity) (by linarith) hn)

end ChargeLimit.Laplace
