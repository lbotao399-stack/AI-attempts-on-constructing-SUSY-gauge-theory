import TargetProductAtlas.TargetNear
import TargetProductAtlas.ProductTable

/-! Identification on one countable product table suffices when the limits on each box have a uniform bound. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}


variable {o : Ops V} {o' : Ops (Paper.Field → ℂ)}

variable {D : Box k} {P : Path c N a β Z}
theorem TableLimit.box (h : TableLimit G j c N a β Z) (E : Euclidean o G)
    (B : BoundedProducts c N a β Z) (l : Fin k → Paper.Field) (p : RegionCode k)
    (u : Inputs (blocks p.val)) :
    Tendsto (fun m => capReading (latticeForm c N a β Z l) m (vals u)) atTop
      (𝓝 (target G j l (Boundary.tensor (vals u)))) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hd : 0 < ε/3 := by positivity
  have hv := (near_rows p.property (B k l _ p.property) u hd).and
    (target_near (j := j) E l p.property u hd)
  obtain ⟨v,⟨h₁,h₂⟩,i,rfl⟩ := mem_closure_iff_nhds.mp (dense_table p u) _ hv
  filter_upwards [h₁,Metric.tendsto_nhds.mp (h k l p i) _ hd] with m hm hn
  unfold sample at hn
  apply lt_of_le_of_lt (dist_triangle4_right _ _
    (capReading (latticeForm c N a β Z l) m (vals (table p i)))
    (target G j l (Boundary.tensor (vals (table p i)))))
  linarith

theorem TableLimit.limits (h : TableLimit G j c N a β Z) (E : Euclidean o G)
    (B : BoundedProducts c N a β Z) : ProductLimits G j c N a β Z := by
  intro k l u hu
  obtain ⟨p,hp⟩ := covers_factor hu
  exact ⟨_,rows_converge (B k l _ p.property) hp,
    h.box E B l p (fun i => ⟨u i,hp i⟩)⟩

end
end TargetReconstruction.UniformOrder
