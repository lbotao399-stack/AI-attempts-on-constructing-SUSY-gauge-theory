import XuGap.TransportUniform
import XuGap.WardImbalanceTangent

/-! Exponential moment and probability of a nonzero index under the actual positive-mass law. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology XuGap.WardImbalance
variable {r : XuGap.ActualU1FiniteRegulator} {b ρ κ D F : ℝ} {J : ℕ}

def coefficient (D F : ℝ) (J : ℕ) := 256*(barrier J D + F) / goldStep^2

theorem index_rate (hk : 0 < κ) (hd : 0 ≤ D)
    (h : Nonempty (Experiment r b ρ κ D F J))
    (hv : suppression b ρ κ * (barrier J D + F) ≤ 1/8) :
    0 ≤ event r (r.spacing*ρ) ∧
    4 * event r (r.spacing*ρ) ≤ moment r (r.spacing*ρ) ∧
    moment r (r.spacing*ρ) ≤ strong r (r.spacing*ρ) goldStep ∧
    strong r (r.spacing*ρ) goldStep ≤ coefficient D F J * suppression b ρ κ := by
  obtain ⟨t⟩ := h
  letI := t.space
  letI := t.prob
  have hp := mul_pos r.spacing_pos t.physical
  have hM : 0 < probeMass r κ b := div_pos (mul_pos r.spacing_pos hk) t.running
  have hu := suppression_nonneg b ρ κ
  obtain ⟨h₀,hs⟩ := small_box hu (barrier_nonneg J hd) t.tolerance t.error hv
  have hw := (actual_moments hp hM t.marginal t.tests t.transport hd t.samples
    (K := barrier J D) le_rfl hu t.residual h₀ hs).2
  refine ⟨?_,event_le r _ hp,moment_strong r _ hp goldStep,?_⟩
  · unfold event
    exact integral_nonneg fun _ => by unfold occupied; split <;> norm_num
  unfold coefficient
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos goldStep_pos 2)).mpr
  linarith only [hw,t.error]

theorem index_zero {R : XuGap.ActualU1FiniteStages} {B P : ℕ → ℝ}
    (hk : 0 < κ) (hd : 0 ≤ D)
    (h : ∀ᶠ i in atTop, Nonempty (Experiment (R i) (B i) (P i) κ D F J))
    (ht : Tendsto (fun i => B i * P i) atTop (𝓝 0)) :
    Tendsto (fun i => event (R i) ((R i).spacing*P i)) atTop (𝓝 0) ∧
    Tendsto (fun i => moment (R i) ((R i).spacing*P i)) atTop (𝓝 0) ∧
    Tendsto (fun i => strong (R i) ((R i).spacing*P i) goldStep) atTop (𝓝 0) := by
  have he := h.and (small_regime ht κ (barrier J D + F))
  refine ⟨vanish_moment (κ := κ) (G := coefficient D F J) ht ?_,
    vanish_moment (κ := κ) (G := coefficient D F J) ht ?_,
    vanish_moment (κ := κ) (G := coefficient D F J) ht ?_⟩
  all_goals
    filter_upwards [he] with i hi
    obtain ⟨ha,hb,hc,hu⟩ := index_rate hk hd hi.1 hi.2
    constructor <;> linarith only [ha,hb,hc,hu]

#print axioms XuGap.LocalIndex.coefficient
#print axioms XuGap.LocalIndex.index_rate
#print axioms XuGap.LocalIndex.index_zero

end XuGap.LocalIndex
end
