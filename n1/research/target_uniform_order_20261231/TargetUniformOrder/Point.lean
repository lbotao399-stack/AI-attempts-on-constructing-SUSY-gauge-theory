import TargetUniformOrder.Forms

/-! Two successive pointwise limits imply point bounds on nested tails. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem point_bounds {A : ArrayForm X} {K : Set X}
    (h : ∀ f ∈ testsOn K, ∃ (S : ℕ → ℂ) (b : ℂ),
      (∀ᶠ m in atTop, Tendsto (fun n => A m n f) atTop (𝓝 (S m))) ∧
      Tendsto S atTop (𝓝 b)) : PointBounds A K := by
  intro f hf
  obtain ⟨S,b,hd,hS⟩ := h f hf
  refine ⟨‖b‖ + 1,?_⟩
  filter_upwards [hd,hS.norm.eventually (gt_mem_nhds (lt_add_one ‖b‖))] with m hm hsm
  exact ((hm.norm.eventually (gt_mem_nhds hsm))).mono fun _ hn => le_of_lt hn

theorem cover_index {A : ArrayForm X} {K : Set X} (h : PointBounds A K)
    (f : testsOn K) : ∃ N : ℕ, ∀ m ≥ N, Tail A m f.val N := by
  obtain ⟨C,hC⟩ := h f.val f.property
  obtain ⟨p,hp⟩ := exists_nat_gt C
  obtain ⟨q,hq⟩ := eventually_atTop.1 hC
  refine ⟨max p q,fun m hm ε hε => ?_⟩
  filter_upwards [hq m ((le_max_right p q).trans hm)] with n hn
  exact hn.trans ((hp.le.trans (Nat.cast_le.mpr (le_max_left p q))).trans
    (le_add_of_nonneg_right hε.le))

end
end TargetReconstruction.UniformOrder
