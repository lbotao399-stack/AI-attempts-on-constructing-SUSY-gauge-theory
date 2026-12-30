import SectorRunning.Upper

/-! The loss is integrable and its mean is bounded by the unsplit theory. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth

structure Readout (D : Decomposition T) (b : D.Λ → ℂ) (u : ℂ) (v : ℝ) : Prop where
  limits : ∃ w : ℕ → Block T, (∀ n, bounded (w n)) ∧
    Tendsto (fun n => vev T (w n)) atTop (𝓝 u) ∧
    Tendsto (fun n => (vev T (square T (w n))).re) atTop (𝓝 v) ∧
    ∀ᵐ a ∂D.μ, Tendsto (fun n => vev (D.F a).theory (w n)) atTop (𝓝 (b a))

theorem Readout.bound {b : D.Λ → ℂ} {u : ℂ} {v : ℝ}
    (h : Readout D b u v) (hd : Decomposes D) (z : ℂ) :
    Integrable (fun a => loss z (b a)) D.μ ∧
    (∫ a, loss z (b a) ∂D.μ) ≤ budget u v z := by
  haveI := D.prob
  obtain ⟨w,hw,hu,hv,ha⟩ := h.limits
  have hf (n : ℕ) := (hd.average (w n) (hw n)).1
  obtain ⟨hi,hl⟩ := loss_limit hf ha z
  refine ⟨hi,le_of_tendsto_of_tendsto hl (budget_limit hu hv z) ?_⟩
  apply Eventually.of_forall
  intro n
  change (∫ a, loss z (vev (D.F a).theory (w n)) ∂D.μ) ≤ err T (w n) z
  rw [← (avg_err hd (hw n) z).2]
  have hm : Integrable (fun a => loss z (vev (D.F a).theory (w n))) D.μ :=
    (integrable_const (1:ℝ)).mono'
      ((loss_cont z).comp_aestronglyMeasurable (hf n).aestronglyMeasurable)
      (Eventually.of_forall fun _ => loss_bound _ _)
  apply integral_mono_ae hm (avg_err hd (hw n) z).1
  filter_upwards [hd.operators] with a h
  exact (min_le_left _ _).trans (controls h.fields (w n) z)

#print axioms SectorRunning.Readout
#print axioms SectorRunning.Readout.bound

end SectorRunning
end
