import TargetCellBounds.SelectRows

/-! The row-limit maps are equicontinuous in each common product box for sufficiently large periods. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {k : ℕ} {D : Box k} {A : ArrayForm (Sites k)} {s : Fin k → Orders}

theorem near_rows (hd : Separated D) (h : BoundedRows A D)
    (u : Inputs D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ v in 𝓝 u, ∀ᶠ m in atTop,
      dist (capReading A m (vals u)) (capReading A m (vals v)) < ε := by
  obtain ⟨L,s,_,hl⟩ := h
  have h₀ : changeBound L s u u < ε := by rwa [change_self]
  filter_upwards [(change_continuous L s u).continuousAt.eventually (gt_mem_nhds h₀)] with v hv
  exact hl.mono fun _ hm => (cap_change hd hm u v).trans_lt hv

theorem rows_converge (h : BoundedRows A D) {u : Factors k} (hu : InBox u D) :
    ∀ᶠ m in atTop, Tendsto (rowSamples A m u) atTop (𝓝 (capReading A m u)) := by
  obtain ⟨_,_,_,H⟩ := h
  exact H.mono fun _ hm => (hm u hu).cap.1

theorem bounded_caps (h : BoundedRows A D) {u : Factors k} (hu : InBox u D) :
    ∃ R : ℝ, ∀ᶠ m in atTop, ‖capReading A m u‖ ≤ R := by
  obtain ⟨L,s,_,H⟩ := h
  exact ⟨L * ∏ i, gauge (s i) (u i),H.mono fun _ hm => (hm u hu).cap.2⟩

end
end TargetReconstruction.UniformOrder
