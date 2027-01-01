import TargetUniformOrder.Interior
import TargetProductReadings.ProductBaire
import TargetProductReadings.Mixed

/-! A single product neighbourhood of zero works for the entire sequence of multilinear readings. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ} {D : Box k} {A : ℕ → TestSpace (Sites k) →ₗ[ℂ] ℂ}

theorem rectangle_bound (h : Separated D)
    (hc : ∀ n, Continuous (fun u : Inputs D => A n (Boundary.tensor (vals u))))
    (hb : ∀ u, InBox u D → ∃ C : ℝ, ∀ n, ‖A n (Boundary.tensor u)‖ ≤ C) :
    ∃ (C : ℝ) (s : Fin k → Orders) (r : Fin k → ℝ),
      0 ≤ C ∧ (∀ i, 0 < r i) ∧ ∀ u, InBox u D → (∀ i, gauge (s i) (u i) < r i) →
        ∀ n, ‖A n (Boundary.tensor u)‖ ≤ C := by
  obtain ⟨N,g,U,hU,hbound⟩ := open_rectangle h hc hb
  choose s r hr H using fun i => relative_ball (g i)
    (mem_interior_iff_mem_nhds.mpr (hU i)) (h.compact i).isClosed
  refine ⟨(2:ℝ)^k * N,s,r,by positivity,hr,fun u hu hg n => ?_⟩
  have e : vals g - (vals g - u) = u := sub_sub_cancel _ _
  rw [← e]
  apply corner_bound
  intro t
  let v : Inputs D := fun i => if i ∈ t then
    ⟨(g i).val - u i,tsupport_sub_subset (h.compact i).isClosed (g i).property (hu i)⟩ else g i
  have he : corner (vals g) (vals g - u) t = vals v := by
    funext i
    by_cases hi : i ∈ t <;> simp [corner,vals,v,hi]
  rw [he]
  apply hbound v _ n
  intro i
  by_cases hi : i ∈ t
  · simpa only [v,if_pos hi] using H i (u i) (hu i) (hg i)
  · simpa only [v,if_neg hi] using mem_of_mem_nhds (hU i)

end
end TargetReconstruction.UniformOrder
