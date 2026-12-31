import ChargeLimit.FlowExponent
import ChargeLimit.FlowRemainder

/-! The exponential symbol and all its first directional derivatives
are in the decaying class. The second-order estimate is uniform over
the entire spectral cone, with no cutoff dependence. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : Rep E} {φ : R.Character} {p : Fin 4 → ℝ} {z : Four}

def derivativeSymbol (z h : Four) (ξ : X) := heatSymbol z ξ * oscillation h ξ

lemma heat_vanish (hz : z ∈ future) : Vanishing (heatSymbol z) := by
  refine ⟨(oscillation_smooth z).cexp,fun ε he => ?_⟩
  have ht : Tendsto (fun s : ℝ => Real.exp (-rate z * s)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 _ (rate_pos hz)
  obtain ⟨B,hB⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds he))
  exact ⟨B,fun p hp h => (heatSymbol_bound hp le_rfl).trans_lt (hB _ h)⟩

lemma derivative_vanish (hz : z ∈ future) (h : Four) : Vanishing (derivativeSymbol z h) := by
  refine ⟨(heat_vanish hz).1.mul (oscillation_smooth h),fun ε he => ?_⟩
  have ht : Tendsto (fun s : ℝ => s * Real.exp (-rate z * s) * (4 * ‖h‖)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ (rate_pos hz)).mul_const
      (4 * ‖h‖)
  obtain ⟨B,hB⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds he))
  refine ⟨B,fun p hp hs => lt_of_le_of_lt ?_ (hB _ hs)⟩
  rw [derivativeSymbol,norm_mul]
  exact (mul_le_mul (heatSymbol_bound hp le_rfl) (oscillation_bound hp h)
    (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)

theorem symbol_quadratic (hp : cone p) (z h : Four) {d : ℝ} (hd : 0 < d)
    (ha : d ≤ rate z) (hb : d ≤ rate (z+h)) :
    ‖heatSymbol (z+h) (freq p) - heatSymbol z (freq p) - derivativeSymbol z h (freq p)‖ ≤
      48 * (2 / d^2) * ‖h‖^2 := by
  have hf := heatSymbol_bound hp hb
  unfold derivativeSymbol heatSymbol at *
  rw [oscillation_add] at hf ⊢
  refine (exp_two_ends (heatSymbol_bound hp ha) hf).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (oscillation_bound hp h) 2) (by positivity)).trans ?_
  have hh := mul_le_mul_of_nonneg_right (damped_square hd hp.1) (sq_nonneg ‖h‖)
  linarith

end ChargeLimit.Heat
