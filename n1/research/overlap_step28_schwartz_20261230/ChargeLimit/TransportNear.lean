import ChargeLimit.TransportRatio

/-! The slow matrix estimate gives a lower bound before any choice of an inverse. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}

abbrev Slow := Read →ₗ[ℂ] Read

structure Near (C L H : ℝ) (M : Slow) : Prop where
  low : 1/2 ≤ H
  high : H ≤ 2
  close : ∀ x, ‖(Real.sqrt L : ℂ) • M x - (H:ℂ) • x‖ ≤ C/L * ‖x‖

variable {M : Slow}

lemma Near.interval (h : Near C L H M) (x : Read) :
    |Real.sqrt L * ‖M x‖ - H * ‖x‖| ≤ C/L * ‖x‖ := by
  have hh : 0 ≤ H := by linarith [h.low]
  have he := (abs_norm_sub_norm_le ((Real.sqrt L:ℂ) • M x) ((H:ℂ) • x)).trans (h.close x)
  simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh,
    abs_of_nonneg (Real.sqrt_nonneg L)] using he

lemma Near.lower (h : Near C L H M) (hL : Ratio C L) (x : Read) :
    ‖x‖ ≤ 4 * Real.sqrt L * ‖M x‖ := by
  have h₁ := (abs_le.mp (h.interval x)).1
  have h₂ := mul_le_mul_of_nonneg_right hL.small (norm_nonneg x)
  have h₃ := mul_le_mul_of_nonneg_right h.low (norm_nonneg x)
  linarith

lemma Near.upper (h : Near C L H M) (hL : Ratio C L) (x : Read) :
    Real.sqrt L * ‖M x‖ ≤ 3 * ‖x‖ := by
  have h₁ := (abs_le.mp (h.interval x)).2
  have h₂ := mul_le_mul_of_nonneg_right hL.small (norm_nonneg x)
  have h₃ := mul_le_mul_of_nonneg_right h.high (norm_nonneg x)
  linarith [norm_nonneg x]

theorem Near.injective (h : Near C L H M) (hL : Ratio C L) : Function.Injective M := by
  intro x y he
  have hz := h.lower hL (x-y)
  rw [map_sub,he,sub_self,norm_zero,mul_zero] at hz
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)

end ChargeLimit.Transport
