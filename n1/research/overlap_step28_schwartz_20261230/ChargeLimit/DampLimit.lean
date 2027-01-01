import ChargeLimit.DampGain

/-! Iteration with a summable sequence of Lipschitz bounds gives existence and an a posteriori error estimate. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

def Mixes (f : Field N → Field N) := ∀ (n : ℕ) (X Y : Field N),
  ‖f^[n] X - f^[n] Y‖ ≤ L.gain n * ‖X-Y‖

def limit (f : Field N → Field N) := limUnder atTop (fun n : ℕ => f^[n] 0)

namespace Mixes

variable {L : Bounds c} {f : Field N → Field N}

lemma summable_steps (h : L.Mixes f) (X : Field N) (n : ℕ) :
    dist (f^[n] X) (f^[n.succ] X) ≤ L.gain n * ‖X-f X‖ := by
  rw [dist_eq_norm,Function.iterate_succ_apply]
  exact h n _ _

lemma converges (h : L.Mixes f) :
    Tendsto (fun n : ℕ => f^[n] 0) atTop (𝓝 (limit f)) := by
  obtain ⟨Y,hy⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable (f:=fun n => f^[n] 0) _
      (h.summable_steps 0) (L.series.mul_right _))
  rwa [limit,hy.limUnder_eq]

lemma continuous (h : L.Mixes f) : Continuous f := by
  have hl : LipschitzWith ⟨L.gain 1,(L.gain_pos _).le⟩ f :=
    LipschitzWith.of_dist_le_mul fun X Y => by
      rw [dist_eq_norm,dist_eq_norm]
      exact h 1 X Y
  exact hl.continuous

theorem fixed (h : L.Mixes f) : f (limit f) = limit f := by
  have h1 := (h.continuous.tendsto _).comp h.converges
  have h2 := h.converges.comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def,Function.iterate_succ_apply'] at h1 h2
  exact tendsto_nhds_unique h1 h2

lemma approaches (h : L.Mixes f) (X : Field N) :
    Tendsto (fun n : ℕ => f^[n] X) atTop (𝓝 (limit f)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hz := L.series.tendsto_atTop_zero.mul_const ‖X-limit f‖
  rw [zero_mul] at hz
  apply squeeze_zero (fun _ => dist_nonneg) _ hz
  intro n
  have k := h n X (limit f)
  rw [Function.iterate_fixed h.fixed n] at k
  rw [dist_eq_norm]
  exact k

theorem unique (h : L.Mixes f) (hx : f X = X) : X = limit f := by
  have he := h.approaches X
  simp only [Function.iterate_fixed hx] at he
  exact tendsto_nhds_unique tendsto_const_nhds he

theorem residual (h : L.Mixes f) (X : Field N) :
    ‖X-limit f‖ ≤ L.total * ‖X-f X‖ := by
  have he := dist_le_tsum_of_dist_le_of_tendsto₀ _
    (h.summable_steps X) (L.series.mul_right _) (h.approaches X)
  rw [dist_eq_norm,tsum_mul_right] at he
  exact he

end Mixes

end Bounds

end ChargeLimit.Chart
