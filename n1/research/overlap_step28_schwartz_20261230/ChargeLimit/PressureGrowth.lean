import ChargeLimit.PressurePartition
import ChargeLimit.LatticeLinear

/-! Along every target scaling sequence the pure comparison loses
more than any fixed power of the spacing or of the period. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Pressure
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Filter Ordered Minor
open scoped Topology

variable {L : Regulators}

lemma periods (h : L.Scaling) : Tendsto (fun r => (L.N r:ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ h.period
  filter_upwards [h.spacing.eventually (gt_mem_nhds zero_lt_one)] with r hr
  exact mul_le_of_le_one_right (by positivity) hr.le

lemma large (h : L.Scaling) : ∀ᶠ r in atTop, 3 ≤ (L.N r).val := by
  filter_upwards [(periods h).eventually (eventually_ge_atTop 3)] with r hr
  exact_mod_cast hr

lemma pure_loss (h : L.Scaling) (m : ℕ) :
    Tendsto (fun r => (L.N r:ℝ)^m / loss (L.N r) (L.β r) L.c) atTop (𝓝 0) := by
  have hp := periods h
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m:ℝ) (3/98)
    (by norm_num)).comp hp
  simp only [Function.comp_def,Real.rpow_natCast] at ht
  refine squeeze_zero' ?_ ?_ ht
  · exact Eventually.of_forall fun r => div_nonneg (by positivity)
      (zero_le_one.trans (one_le_loss _ _ h.cutoff))
  filter_upwards [large h,hp.eventually (eventually_ge_atTop 1)] with r hr he
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _)
  refine (Real.exp_le_exp.mpr ?_).trans (loss_lower hr _ h.cutoff)
  unfold rate
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ he (by decide)) (by norm_num)

theorem superpolynomial (h : L.Scaling) (m j : ℕ) :
    Tendsto (fun r => (L.a r)⁻¹^m * ((L.N r:ℝ)*L.a r)^j /
      loss (L.N r) (L.β r) L.c) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (pure_loss h (m+j))
  · exact Eventually.of_forall fun r => div_nonneg (by have := h.positive r; positivity)
      (zero_le_one.trans (one_le_loss _ _ h.cutoff))
  filter_upwards [h.period.eventually (eventually_ge_atTop 1),
    h.spacing.eventually (gt_mem_nhds zero_lt_one)] with r hp ha
  have hz := h.positive r
  have hu : (L.a r)⁻¹ ≤ (L.N r:ℝ) := by rw [← one_div,div_le_iff₀ hz]; exact hp
  have hv := mul_le_of_le_one_right (show 0 ≤ (L.N r:ℝ) by positivity) ha.le
  apply div_le_div_of_nonneg_right _ (zero_le_one.trans (one_le_loss _ _ h.cutoff))
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hu m)
    (pow_le_pow_left₀ (by positivity) hv j) (by positivity) (by positivity)

end ChargeLimit.Pressure
