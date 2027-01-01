import ChargeLimit.NearRay.Error

/-! An estimate for the maximum over any such short interval, including identically zero sample values until normalization is imposed. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.NearRay

open DiskJet (Region coefficient)
variable {n m k j D : ℕ} {A B M d : ℝ} {x : ℂ} {f : ℂ → ℂ}

lemma tail (hd : 0 < D) (hn : 0 < n) (hm : M ≤ 4^n) :
    M * (1/128)^n + (12*(D:ℝ))^n * (M * ((1/128)*(1/(D:ℝ)))^n) ≤ 1/2 := by
  rw [mul_left_comm _ M,← mul_pow,
    show 12*(D:ℝ)*(1/128*(1/D)) = 3/32 by field_simp; ring]
  refine (add_le_add (mul_le_mul_of_nonneg_right hm (by positivity))
    (mul_le_mul_of_nonneg_right hm (by positivity))).trans ?_
  rw [← mul_pow,← mul_pow]
  have ha := pow_le_of_le_one (by norm_num : (0:ℝ) ≤ 4*(1/128)) (by norm_num) hn.ne'
  have hb := pow_le_of_le_one (by norm_num : (0:ℝ) ≤ 4*(3/32)) (by norm_num) hn.ne'
  linarith only [ha,hb]

theorem extrapolate (h : Region f 1 256 M) (hd : 0 < D) (hn : 0 < n) (hm : M ≤ 4^n)
    (hf : f (-1) = 1) (ha : 0 ≤ A) (hu : ∀ j, j < n → ‖f ((turn D n j:ℂ)-1)‖ ≤ A) :
    1/2 ≤ (12*(D:ℝ))^n * A := by
  have hp := (norm_nonneg _).trans h.center.2
  have hh : ∀ j : ℕ, j < n → ‖polynomial f D n (-width D n + ↑(D*n) + j)‖ ≤
      M * ((1/128)*(1/(D:ℝ)))^n + A := by
    intro j hj
    refine (norm_le_norm_sub_add _ (f ((turn D n j:ℂ)-1))).trans (add_le_add ?_ (hu j hj))
    rw [norm_sub_rev]
    exact error h hd hj
  have hs := across hd (diff_zero f D n) (by positivity) hh
  have ht := (norm_le_norm_sub_add _ _).trans (add_le_add (start h D hn) hs)
  rw [hf,norm_one,mul_add] at ht
  linarith only [ht,tail hd hn hm]

end ChargeLimit.NearRay
