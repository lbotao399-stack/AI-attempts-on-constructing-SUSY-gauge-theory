import TargetProductAtlas.AllRows

/-! Extend Cauchy convergence of the period limits to every supported tuple with the same outer subsequence. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}


variable {g : ℕ → ℕ}

theorem capturedCaps.box (h : capturedCaps c N a β Z g) (hg : StrictMono g)
    (B : BoundedProducts c N a β Z) (l : Fin k → Paper.Field) (p : RegionCode k)
    (u : Inputs (blocks p.val)) :
    CauchySeq (fun n => capReading (latticeForm c N a β Z l) (g n) (vals u)) := by
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  have hd : 0 < ε/3 := by positivity
  have hv := near_rows p.property (B k l _ p.property) u hd
  obtain ⟨v,h₁,i,rfl⟩ := mem_closure_iff_nhds.mp (dense_table p u) _ hv
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hg.tendsto_atTop.eventually h₁)
  obtain ⟨L,hL⟩ := Metric.cauchySeq_iff.mp (h k l p i) _ hd
  refine ⟨max M L,fun n hn r hr => ?_⟩
  have h₂ := hM n ((le_max_left _ _).trans hn)
  have h₃ := hM r ((le_max_left _ _).trans hr)
  have h₄ := hL n ((le_max_right _ _).trans hn) r ((le_max_right _ _).trans hr)
  unfold sample at h₄
  apply lt_of_le_of_lt (dist_triangle4_right _ _
    (capReading (latticeForm c N a β Z l) (g n) (vals (table p i)))
    (capReading (latticeForm c N a β Z l) (g r) (vals (table p i))))
  linarith

end
end TargetReconstruction.UniformOrder
