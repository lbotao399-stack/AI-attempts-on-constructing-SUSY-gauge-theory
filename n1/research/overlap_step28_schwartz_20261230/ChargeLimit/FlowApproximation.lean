import ChargeLimit.FlowSpectrum
import ChargeLimit.HeatRecovery

/-! The real boundary action is precisely the original unitary
representation. Quantitative norm recovery holds after one smear. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : Rep E} {φ : R.Character} {p : Fin 4 → ℝ} {z : Four}

open FourierTransform

lemma energy_bound (hp : cone p) (f : Test) :
    p 3 * ‖f (freq p)‖ ≤ 2 * Real.pi * jet 1 0 f := by
  have he : p 3 = 2 * Real.pi * ‖freq p 3‖ := by
    change _ = 2 * Real.pi * ‖metric 3 * p 3 / (2 * Real.pi)‖
    rw [show metric 3 = 1 from if_pos rfl,one_mul,Real.norm_of_nonneg
      (div_nonneg hp.1 (by positivity)),mul_div_cancel₀ _ (by positivity)]
  calc
    _ = 2 * Real.pi * (‖freq p 3‖ * ‖f (freq p)‖) := by rw [← mul_assoc,← he]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (freq p) 3) (norm_nonneg _)).trans
        (by simpa only [pow_one,norm_iteratedFDeriv_zero] using f.le_seminorm ℂ 1 0 (freq p)))
      (by positivity)

lemma exp_loss {u : ℝ} (hu : 0 ≤ u) : ‖exp (-(u:ℂ)) - 1‖ ≤ u := by
  rw [← ofReal_neg,← ofReal_exp,← ofReal_one,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)))]
  linarith [Real.add_one_le_exp (-u)]

namespace Forward
variable (hr : Forward R) {t : ℝ}

theorem smear_rate (ht : 0 < t) (f : Test) :
    ‖hr.element (tick t) * R.A (𝓕 f) - R.A (𝓕 f)‖ ≤ t * (2 * Real.pi * jet 1 0 f) := by
  have hj : 0 ≤ jet 1 0 f := apply_nonneg _ _
  refine character_norm (by positivity) fun φ => ?_
  rw [map_sub,map_mul,smear_signal,hr.element_val (tick_future ht)]
  by_cases hl : Live φ
  · have hp := hl.allowed hr
    rw [hl.signal_eq,hl.signal_eq,heatSymbol,oscillation_tick,← sub_one_mul,norm_mul]
    refine (mul_le_mul_of_nonneg_right (exp_loss (mul_nonneg ht.le hp.1))
      (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (energy_bound hp f) ht.le
  simp only [silent hl,mul_zero,sub_zero,norm_zero]
  positivity

theorem smear_recovered (f : Test) (v : E) :
    (R.A (𝓕 f)).val v ∈ hr.flow.recovered := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun t => hr.element (tick t) * R.A (𝓕 f))
      (𝓝[>] 0) (𝓝 (R.A (𝓕 f))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb := ht.mul_const (2 * Real.pi * jet 1 0 f)
    rw [zero_mul] at hb
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun _ hs => hr.smear_rate hs f) hb
  exact ((R.eval v).continuous.tendsto _).comp hu

theorem recovery (v : E) :
    Tendsto (fun t => hr.flow.act (tick t) v) (𝓝[>] 0) (𝓝 v) := by
  apply hr.flow.recover
  refine hr.flow.closed_recovered.mem_of_tendsto (R.approximate v) ?_
  filter_upwards with n
  have hh := hr.smear_recovered (𝓕⁻ (Spectral.mollifier n)) v
  rw [fourier_fourierInv_eq] at hh
  exact hh

theorem boundary (x : X) (v : E) :
    Tendsto (fun t => hr.flow.move t x v) (𝓝[>] 0) (𝓝 (R.U x v)) := by
  refine (((R.op x).continuous.tendsto _).comp (hr.recovery v)).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  rw [hr.move ht]
  rfl

end Forward
end ChargeLimit.Heat
