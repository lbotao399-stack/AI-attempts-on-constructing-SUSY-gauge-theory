import TargetProductPeriods.ClosedFamily
import TargetProductPeriods.DiskCorners

/-! One outer threshold for all tests in a product neighbourhood, and a uniform bound on their inner limits. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ} {D : Box k} {A : ArrayForm (Sites k)} {s : Fin k → Orders}

theorem common_rows (h : Separated D) (P : ∀ u, InBox u D → ∃ z, ReadsTo A u z)
    (ho : ProductOrder A D) :
    ∃ (C : ℝ) (s : Fin k → Orders) (r : Fin k → ℝ),
      0 ≤ C ∧ (∀ i, 0 < r i) ∧ ∀ᶠ m in atTop, ∀ u, InBox u D →
        (∀ i, gauge (s i) (u i) < r i) → Disk (rowSamples A m u) C := by
  obtain ⟨t,ht⟩ := ho
  obtain ⟨N,g,hg⟩ := family_ball h P t
  replace hg := mem_interior_iff_mem_nhds.mp hg
  rw [nhds_pi] at hg
  obtain ⟨F,U,hU,hsub⟩ := Filter.mem_pi'.mp hg
  choose s r hr H using fun i => relative_ball (g i)
    (mem_interior_iff_mem_nhds.mpr (hU i)) (h.compact i).isClosed
  refine ⟨(2:ℝ)^k * N,s,r,by positivity,hr,?_⟩
  filter_upwards [eventually_ge_atTop N,ht] with m hm hp
  intro u hu he
  rw [← sub_sub_cancel (vals g) u]
  apply disk_corners
  intro T
  let v : Inputs D := fun i => if i ∈ T then
    ⟨(g i).val - u i,tsupport_sub_subset (h.compact i).isClosed (g i).property (hu i)⟩ else g i
  have hv : corner (vals g) (vals g - u) T = vals v := by
    funext i
    by_cases hi : i ∈ T <;> simp [corner,vals,v,hi]
  rw [hv]
  refine hsub (a := v) ?_ m hm hp
  intro i _
  by_cases hi : i ∈ T
  · simpa only [v,if_pos hi] using H i (u i) (hu i) (he i)
  · simpa only [v,if_neg hi] using mem_of_mem_nhds (hU i)

end
end TargetReconstruction.UniformOrder
