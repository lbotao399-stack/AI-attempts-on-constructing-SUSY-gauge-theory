import ChargeLimit.GaugeRateBottom

/-! Finite-temperature upper and lower bounds at an arbitrary supported coarse field. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace

open Haar (Links law)
open Force (chord)
open TreeHaar (Free fill read)
variable {E : Type} [Fintype E] {N : ℕ+} {r R : ℝ} {F G : Links E}

variable {V : GaugeField N} {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

variable {a b : ℝ}

lemma vol_pos (E : Type) [Fintype E] (hr : 0 < r) : 0 < volumeAt E r := by
  have h := (show 0 < r^dim E by positivity).trans_le (small_ball E hr)
  exact pos_of_mul_pos_right h (by positivity)

theorem upper_exp (hc : IsCutoff c) (V : GaugeField N) (hb : 0 ≤ β) :
    partition β c V ≤ partition 0 c V * Real.exp (-β * bottom c V) := by
  rw [partition,partition,← integral_mul_const]
  apply integral_mono (int_ok β hc V) ((int_ok 0 hc V).mul_const _)
  intro F
  simp only [integrand,neg_zero,zero_mul,Real.exp_zero,mul_one]
  rcases (pre_nn hc V F).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (le_action h) (neg_nonpos.mpr hb))) h.le

theorem lower_exp (hc : IsCutoff c) (h : Available c V) (hb : bottom c V < b) :
    ∃ d > (0:ℝ), ∀ β : ℝ, 0 ≤ β → d * Real.exp (-β * b) ≤ partition β c V := by
  obtain ⟨F,hF,h'⟩ := h.near hb
  obtain ⟨r,hr,he⟩ := cap_base F (((pre_cont hc V).continuousAt.eventually
    (lt_mem_nhds (half_lt_self hF))).and ((action_cont V).continuousAt.eventually (gt_mem_nhds h')))
  refine ⟨volumeAt (Free N) r * (prefactor c V F / 2),
    mul_pos (vol_pos _ hr) (half_pos hF),fun β hβ => ?_⟩
  rw [mul_assoc]
  apply restrict_lower (int_ok β hc V) (int_nn β hc V) F hr
  intro G hG
  have hh := he G hG
  exact mul_le_mul hh.1.le (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hh.2.le (neg_nonpos.mpr hβ))) (Real.exp_pos _).le
    (pre_nn hc _ _)

end ChargeLimit.Laplace
