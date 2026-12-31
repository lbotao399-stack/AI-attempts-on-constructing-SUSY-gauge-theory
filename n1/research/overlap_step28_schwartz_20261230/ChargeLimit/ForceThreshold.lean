import ChargeLimit.ForceAbsorb

/-! The threshold tends to zero while the dimensionless cost per flag
beats every fixed power of the coupling. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

open Filter

lemma threshold_pos {β : ℝ} (hβ : 0 < β) : 0 < threshold β :=
  div_pos (scale_pos β) (Real.sqrt_pos.mpr hβ)

lemma threshold_eq {β : ℝ} (hβ : 0 < β) :
    β * threshold β^2 = scale β^2 := by
  rw [threshold,div_pow,Real.sq_sqrt hβ.le,mul_div_cancel₀ _ hβ.ne']

theorem threshold_zero : Tendsto threshold atTop (𝓝 0) := by
  have hh := (isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ) (show (0:ℝ) < 1 from zero_lt_one)).bound
    (show (0:ℝ) < 1/4 by norm_num)
  have h : ∀ᶠ β in atTop, threshold β ≤ Real.exp (-(1/4 * Real.log β)) := by
    filter_upwards [eventually_gt_atTop 0,Real.tendsto_log_atTop.eventually hh,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop 0)] with β hp hs hb
    simp only [Real.rpow_natCast,Real.rpow_one,Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg hb] at hs
    have k : Real.sqrt β = Real.exp (Real.log β/2) := by
      rw [← Real.log_sqrt hp.le,Real.exp_log (Real.sqrt_pos.mpr hp)]
    rw [threshold,scale,k,← Real.exp_sub,Real.exp_le_exp]
    linarith only [hs]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Real.tendsto_log_atTop.const_mul_atTop (show (0:ℝ) < 1/4 by norm_num))))
    ((eventually_gt_atTop 0).mono fun _ h => (threshold_pos h).le) h

theorem paid {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun β : ℝ => β^k * Real.exp (-c * scale β^2)) atTop (𝓝 0) := by
  have h := tendsto_neg_atTop_atBot.comp
    (((tendsto_pow_atTop (α:=ℝ) (n:=2) (by decide)).comp scale_top).const_mul_atTop (half_pos hc))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp h) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with β hp
    exact mul_nonneg (pow_nonneg hp.le k) (Real.exp_pos _).le
  filter_upwards [absorb hc k] with β hb
  simpa only [mul_one,neg_mul] using! hb 1 le_rfl

end ChargeLimit.Force
