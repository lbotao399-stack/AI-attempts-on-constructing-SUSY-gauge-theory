import ChargeLimit.DiskJetStep

/-! A single branch and uniform bound for one half of the principal logarithm. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.DiskJet

variable {f : ℂ → ℂ} {L r M a b : ℝ} {z : ℂ}

def logarithm (f : ℂ → ℂ) (z : ℂ) := Complex.log (f z) / 2

lemma small_log :
    ∃ d : ℝ, 0 < d ∧ ∀ w : ℂ, ‖w-1‖ < d → w ∈ Complex.slitPlane ∧ ‖Complex.log w‖ < 1 := by
  have hc := (Complex.differentiableAt_log Complex.one_mem_slitPlane).continuousAt.norm
  have he : ∀ᶠ w in 𝓝 (1:ℂ), ‖Complex.log w‖ < 1 :=
    hc.eventually (gt_mem_nhds (by simp))
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane) he)
  exact ⟨d,hd,fun w hw => h (by rwa [mem_ball,dist_eq_norm_sub])⟩

theorem log_region (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ d ≤ r ∧ ∀ {f : ℂ → ℂ} {L : ℝ},
      Region f L r (Real.exp 1) → f 0 = 1 → Region (logarithm f) L d 1 := by
  obtain ⟨ε,hε,h⟩ := small_log
  have hb : 0 < 2*Real.exp 1/r := by positivity
  refine ⟨min r (ε / (2*Real.exp 1/r)),lt_min hr (div_pos hε hb),min_le_left _ _,?_⟩
  intro f L hf he
  refine ⟨hf.length,lt_min hr (div_pos hε hb),fun z hz => ?_⟩
  obtain ⟨hz₁,hz₂⟩ := lt_min_iff.mp hz
  have hs := (hf.change hz₁).trans_lt ((lt_div_iff₀' hb).mp hz₂)
  rw [he] at hs
  obtain ⟨hg,hu⟩ := h _ hs
  refine ⟨((Complex.differentiableAt_log hg).comp z (hf.atPoint z hz₁).1).div_const _,?_⟩
  rw [logarithm,norm_div,Complex.norm_two]
  linarith

end ChargeLimit.DiskJet
