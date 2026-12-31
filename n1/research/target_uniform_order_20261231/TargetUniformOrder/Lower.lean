import TargetUniformOrder.Forms

/-! The old uniform bound implies both of the weaker data. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {A : ArrayForm X} {K : Set X} {s : Orders} {m : ℕ}

theorem UniformBound.common (h : UniformBound A K) : CommonOrder A K := by
  obtain ⟨C,s,h⟩ := h
  refine ⟨s,?_⟩
  filter_upwards [h] with m hm
  refine ⟨max C 0,le_max_right _ _,?_⟩
  filter_upwards [hm] with n hn
  exact fun f hf => (hn f hf).trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
    (apply_nonneg _ _))

theorem UniformBound.point (h : UniformBound A K) : PointBounds A K := by
  obtain ⟨C,s,h⟩ := h
  intro f hf
  exact ⟨C * gauge s f,h.mono fun _ hm => hm.mono fun _ hn => hn f hf⟩

end
end TargetReconstruction.UniformOrder
