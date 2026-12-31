import TargetCellBounds.CapData

/-! A countable dense set in the product of the spaces of supported tests. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {k : ℕ} {D : Box k}

theorem dense_supported {K : Set Space} (h : IsCompact K) :
    ∃ e : ℕ → testsOn K, DenseRange e := by
  obtain ⟨f,hf,hd⟩ := exists_dense_seq K h
  refine ⟨fun i => ⟨f i,hf i⟩,fun g => ?_⟩
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨s,r,hr,H⟩ := relative_ball g (mem_interior_iff_mem_nhds.mpr hU) h.isClosed
  obtain ⟨i,hi⟩ := hd _ g.property s r hr
  have he := H (g.val-f i) (tsupport_sub_subset h.isClosed g.property (hf i)) hi
  refine ⟨⟨f i,hf i⟩,?_,i,rfl⟩
  simpa only [sub_sub_cancel] using he

theorem dense_tuples (h : Separated D) :
    ∃ e : (Fin k → ℕ) → Inputs D, DenseRange e := by
  choose f hf using fun i => dense_supported (h.compact i)
  exact ⟨Pi.map f,DenseRange.piMap hf⟩

end
end TargetReconstruction.UniformOrder
