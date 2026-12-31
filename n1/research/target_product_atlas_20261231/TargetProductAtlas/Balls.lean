import TargetCellBounds.CapData

/-! Approximate any compact set from outside by a finite union of closed balls from one countable family. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

open TopologicalSpace

def netBall (r i : ℕ) := Metric.closedBall (denseSeq Space i) (1/((r:ℝ)+1))

def region (r : ℕ) (s : Finset ℕ) := ⋃ i ∈ s, netBall r i

theorem compact_region (r : ℕ) (s : Finset ℕ) : IsCompact (region r s) :=
  s.isCompact_biUnion fun _ _ => isCompact_closedBall _ _

theorem approximate_region {D : Set Space} (h : IsCompact D)
    {δ : ℝ} (r : ℕ) (hr : 1/((r:ℝ)+1) < δ/2) :
    ∃ s : Finset ℕ, D ⊆ region r s ∧
      ∀ y ∈ region r s, ∃ z ∈ D, dist y z < δ := by
  let a := 1/((r:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  let U (i : ℕ) := Metric.ball (denseSeq Space i) a
  let Good := {i : ℕ // ∃ z ∈ D, z ∈ U i}
  have cov : D ⊆ ⋃ i : Good, U i.val := by
    intro z hz
    obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq Space) z _ ha
    exact mem_iUnion.mpr ⟨⟨i,z,hz,hi⟩,hi⟩
  obtain ⟨t,ht⟩ := h.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) cov
  refine ⟨t.image Subtype.val,fun y hy => ?_,fun y hy => ?_⟩
  · obtain ⟨i,hi,hiy⟩ := mem_iUnion₂.mp (ht hy)
    exact mem_iUnion₂.mpr ⟨i.val,Finset.mem_image_of_mem _ hi,Metric.ball_subset_closedBall hiy⟩
  obtain ⟨i,hi,hiy⟩ := mem_iUnion₂.mp hy
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨z,hz,hj⟩ := j.property
  refine ⟨z,hz,(dist_triangle_right y z (denseSeq Space j.val)).trans_lt ?_⟩
  have h₁ := Metric.mem_closedBall.mp hiy
  have h₂ := Metric.mem_ball.mp hj
  dsimp [a] at h₂
  linarith

end
end TargetReconstruction.UniformOrder
