import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The single-plaquette sixth-order cost along the scales

The radius t_j and next-scale radius δ_j use the inverse coupling x_j
from the paper. The estimate here sums over scales for one plaquette.
It contains no claim about summing over all plaquettes in a growing box.
-/

namespace Paper.ConnectedCutoff
open Filter
open scoped Topology

/-- Evaluating this function at the inverse coupling x_j gives t_j. -/
noncomputable def scaleRadius (x : ℝ) : ℝ :=
  x ^ (-(1/2 : ℝ)) * Real.exp (Real.log (Real.log x) ^ 2)

/-- The exponential correction is eventually bounded by x^(1/12). -/
theorem scale_radius_bound :
    ∀ᶠ x : ℝ in atTop, 0 < scaleRadius x ∧ scaleRadius x ≤ x ^ (-(5/12 : ℝ)) := by
  have hlog : Tendsto (fun y : ℝ => Real.log y ^ 2 / y) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (hlog.comp Real.tendsto_log_atTop).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/12 by norm_num))] with x hx h
  have hp := zero_lt_one.trans hx
  have h' : Real.log (Real.log x) ^ 2 < (1/12) * Real.log x :=
    (div_lt_iff₀ (Real.log_pos hx)).mp h
  unfold scaleRadius
  rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hp, ← Real.exp_add]
  exact ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by linarith only [h'])⟩

/-- The product x_j t_j^6 is eventually dominated by an inverse
three-halves power of x_j, independently of the volume. -/
theorem scale_sixth_bound :
    ∀ᶠ x : ℝ in atTop, x * scaleRadius x ^ 6 ≤ x ^ (-(3/2 : ℝ)) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),scale_radius_bound] with x hx h
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1.le h.2 6) hx.le).trans ?_
  rw [← Real.rpow_mul_natCast hx.le, mul_comm, ← Real.rpow_add_one hx.ne']
  norm_num

variable {x : ℕ → ℝ} {c : ℝ}

private lemma scale_atTop (hc : 0 < c) (hx : ∀ᶠ j : ℕ in atTop, c * (j:ℝ) ≤ x j) :
    Tendsto x atTop atTop :=
  tendsto_atTop_mono' atTop hx (tendsto_natCast_atTop_atTop.const_mul_atTop hc)

theorem scale_radius_tendsto (hc : 0 < c) (hx : ∀ᶠ j : ℕ in atTop, c * (j:ℝ) ≤ x j) :
    Tendsto (fun j => scaleRadius (x j)) atTop (𝓝 0) := by
  have ht := scale_atTop hc hx
  have hr := ht.eventually scale_radius_bound
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 5/12)).comp ht)
    (hr.mono fun _ h => h.1.le) (hr.mono fun _ h => h.2)

theorem scale_delta_tendsto (hc : 0 < c) (hx : ∀ᶠ j : ℕ in atTop, c * (j:ℝ) ≤ x j) :
    Tendsto (fun j => x (j+1) ^ (-(1/2 : ℝ)) * scaleRadius (x j)) atTop (𝓝 0) := by
  have ht := (scale_atTop hc hx).comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_apply,zero_mul] using
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp ht).mul
      (scale_radius_tendsto hc hx)

theorem scale_sixth_summable (hc : 0 < c) (hx : ∀ᶠ j : ℕ in atTop, c * (j:ℝ) ≤ x j) :
    Summable (fun j => x j * scaleRadius (x j) ^ 6) := by
  have hs := (Real.summable_nat_rpow.mpr (by norm_num : -(3/2 : ℝ) < -1)).mul_left
    (c ^ (-(3/2 : ℝ)))
  refine hs.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),hx,(scale_atTop hc hx).eventually scale_sixth_bound]
    with j hj hle h
  have hp : 0 < c * (j:ℝ) := by positivity
  have hxj := hp.trans_le hle
  rw [Real.norm_of_nonneg (mul_nonneg hxj.le (by positivity)),
    ← Real.mul_rpow hc.le (by positivity)]
  exact h.trans (Real.rpow_le_rpow_of_nonpos hp hle (by norm_num))

/-- A norm bound on a single plaquette's weighted action difference
therefore gives absolute summability over scales. -/
theorem scale_error_summable (hc : 0 < c) (hx : ∀ᶠ j : ℕ in atTop, c * (j:ℝ) ≤ x j)
    {A : ℕ → ℝ} {C : ℝ}
    (hA : ∀ᶠ j : ℕ in atTop, |A j| ≤ C * (x j * scaleRadius (x j) ^ 6)) :
    Summable (fun j => |A j|) := by
  refine ((scale_sixth_summable hc hx).mul_left C).of_norm_bounded_eventually_nat ?_
  filter_upwards [hA] with j hj
  rwa [Real.norm_of_nonneg (abs_nonneg _)]


/-- Uniform in the clipping coefficient. This controls the width in inverse
coupling, without turning it into a bound on ratios of partition functions. -/
theorem scale_shift_bound :
    ∀ᶠ x : ℝ in atTop, ∀ d : ℝ, 0 ≤ d → d ≤ 1 →
      |x - x * (1-(1-d)*(scaleRadius x ^ 4/8))| ≤ x ^ (-(2/3 : ℝ)) / 8 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),scale_radius_bound] with x hx h
  intro d hd he
  have hr : x * scaleRadius x ^ 4 ≤ x ^ (-(2/3 : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1.le h.2 4) hx.le).trans ?_
    rw [← Real.rpow_mul_natCast hx.le, mul_comm, ← Real.rpow_add_one hx.ne']
    norm_num
  rw [show x - x * (1-(1-d)*(scaleRadius x ^ 4/8)) =
    (1-d) * (x * scaleRadius x ^ 4) / 8 by ring]
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr he)
    (mul_nonneg hx.le (by positivity))) (by norm_num))]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (by positivity) (sub_le_self _ hd)).trans hr) (by norm_num)

theorem scale_shift_tendsto (hc : 0 < c) (hx : ∀ᶠ j : ℕ in atTop, c * (j:ℝ) ≤ x j)
    (d : ℕ → ℝ) (hd : ∀ᶠ j in atTop, 0 ≤ d j ∧ d j ≤ 1) :
    Tendsto (fun j => x j - x j * (1-(1-d j)*(scaleRadius (x j) ^ 4/8))) atTop (𝓝 0) := by
  have ht := scale_atTop hc hx
  refine squeeze_zero_norm' (a := fun j => x j ^ (-(2/3 : ℝ)) / 8) ?_ ?_
  · filter_upwards [hd,ht.eventually scale_shift_bound] with j h b
    rw [Real.norm_eq_abs]
    exact b (d j) h.1 h.2
  · simpa only [Function.comp_apply,zero_div] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/3)).comp ht).div_const 8

end Paper.ConnectedCutoff
