import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Ring

/-! Logarithmic running cannot be a pure power, even if the
normalization is verified only on a sequence. -/
noncomputable section
open Filter Real
open scoped Topology
namespace ChargeLimit.Ordered

def weightLog (b s : ℝ) : ℝ := log s ^ 2 * s^(-b)

lemma log_with_power {d : ℝ} (hd : 0 < d) :
    Tendsto (fun s : ℝ => log s ^ 2 * s^d) (𝓝[>] 0) (𝓝 0) := by
  have ht := (tendsto_log_mul_rpow_nhdsGT_zero (half_pos hd)).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [mul_pow,pow_two (s ^ (d / 2)),← Real.rpow_add hs,add_halves]

lemma invlog_with_power {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun s : ℝ => (log s)⁻¹ ^ 2 * s^d) (𝓝[>] 0) (𝓝 0) := by
  have hi := Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot.pow 2
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul,Pi.inv_apply,id] using
    hi.mul (ht.rpow_const (Or.inr hd))

theorem log_excludes_power {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0))
    {q : ℕ → ℂ} {b : ℝ} {c : ℂ} (hc : c ≠ 0)
    (h : Tendsto (fun n => (weightLog b (r n):ℂ) * q n) atTop (𝓝 c))
    (d : ℝ) (z : ℂ) (hz : z ≠ 0) :
    ¬ Tendsto (fun n => ↑((r n)^(-d)) * q n) atTop (𝓝 z) := by
  intro ht
  have hp : ∀ᶠ n in atTop, 0 < r n := hr.eventually self_mem_nhdsWithin
  rcases le_or_gt d b with hd|hd
  · have hs := h.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((invlog_with_power (sub_nonneg.mpr hd)).comp hr))
    rw [Complex.ofReal_zero,mul_zero] at hs
    apply hz
    refine tendsto_nhds_unique ht (hs.congr' ?_)
    filter_upwards [hp,hr.eventually ((eventually_lt_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds)] with n hn hn'
    have hl : Real.log (r n) ≠ 0 := (Real.log_neg hn hn').ne
    have he : weightLog b (r n) * ((log (r n))⁻¹ ^ 2 * r n ^ (b-d)) = r n ^ (-d) := by
      rw [weightLog,mul_mul_mul_comm,← mul_pow,mul_inv_cancel₀ hl,one_pow,one_mul,
        ← Real.rpow_add hn]
      ring_nf
    simp only [Function.comp_apply]
    rw [mul_right_comm,← Complex.ofReal_mul,he]
  · have hs := ht.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((log_with_power (sub_pos.mpr hd)).comp hr))
    rw [Complex.ofReal_zero,mul_zero] at hs
    apply hc
    refine tendsto_nhds_unique h (hs.congr' ?_)
    filter_upwards [hp] with n hn
    have he : r n ^ (-d) * (log (r n)^2 * r n ^ (d-b)) = weightLog b (r n) := by
      rw [weightLog,mul_left_comm,← Real.rpow_add hn]
      ring_nf
    simp only [Function.comp_apply]
    rw [mul_right_comm,← Complex.ofReal_mul,he]

end ChargeLimit.Ordered
