import HeatAllOrders

/-! # Step 05. Normalized comparison under polynomial growth

The factor from exponentiating twice the log-weight error absorbs an
arbitrary fixed polynomial growth bound on the normalized marked integral.
-/

namespace Paper.Reflection
open Filter
open scoped Topology

private lemma tilt_exp_bound {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ 1/2) :
    Real.exp t - 1 ≤ 2*t := by
  have h := Real.add_one_le_exp (-t)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos t)] at h
  have he : Real.exp t ≤ 2 := by
    linarith only [h, mul_le_mul_of_nonneg_right hh (Real.exp_pos t).le]
  linarith only [h, mul_le_mul_of_nonneg_right he ht]

/-- The size threshold for this scalar estimate is uniform in p. -/
theorem polynomial_tilt_bound (N : ℕ+) (p : ℕ) (C : ℝ)
    (hN : 786456 ≤ N.val) (hC : 0 ≤ C) :
    (Real.exp (393228 / (N.val:ℝ)^(p+1)) - 1) * (C * (N.val:ℝ)^p) ≤
      786456 * C / (N.val:ℝ) := by
  have hx : (1:ℝ) ≤ (N.val:ℝ) := by exact_mod_cast N.pos
  have hp := zero_lt_one.trans_le hx
  have hpow : (786456:ℝ) ≤ (N.val:ℝ)^(p+1) := by
    rw [pow_succ]
    exact le_trans (by exact_mod_cast hN : (786456:ℝ) ≤ (N.val:ℝ))
      (le_mul_of_one_le_left hp.le (one_le_pow₀ hx))
  have hh : (393228:ℝ) / (N.val:ℝ)^(p+1) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hpow]
  refine (mul_le_mul_of_nonneg_right (tilt_exp_bound (by positivity) hh)
    (by positivity : 0 ≤ C * (N.val:ℝ)^p)).trans ?_
  rw [pow_succ]
  exact le_of_eq (by field_simp; ring)

/-- The same heat schedule accommodates every fixed growth exponent and
every real coefficient along every growing sequence of lattice sizes. -/
theorem polynomial_tilt_limit (n : ℕ → ℕ+) (hn : Tendsto (fun j => (n j).val) atTop atTop)
    (p : ℕ) (C : ℝ) :
    Tendsto (fun j => (Real.exp (393228 / ((n j).val:ℝ)^(p+1)) - 1) *
      (C * ((n j).val:ℝ)^p)) atTop (𝓝 0) := by
  have ht : Tendsto (fun j => ((n j).val:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (786456:ℝ) * |C|)).div_atTop ht)
    (Eventually.of_forall fun j => norm_nonneg _) ?_
  filter_upwards [hn.eventually (eventually_ge_atTop 786456)] with j hj
  have he : 0 ≤ Real.exp (393228 / ((n j).val:ℝ)^(p+1)) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg he, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((n j).val:ℝ)^p)]
  exact polynomial_tilt_bound (n j) p |C| hj (abs_nonneg C)

end Paper.Reflection
