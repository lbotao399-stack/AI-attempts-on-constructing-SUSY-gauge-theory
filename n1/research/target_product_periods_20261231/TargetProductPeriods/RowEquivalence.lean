import TargetProductPeriods.RowWeights

/-! On the original array, common finite order on products is exactly common finite order on joint tests. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

theorem ProductEstimates.polynomial (H : ProductEstimates c N a β Z) :
    PolynomialReads c N a β Z := by
  intro k l K hK hO
  obtain ⟨s,hs,hcov⟩ := patches hK hO
  obtain ⟨b,hb,h1⟩ := join_patches s hs
  obtain ⟨q,hq⟩ := H.built l hb
  refine ⟨q,?_⟩
  filter_upwards [hq] with m hm
  obtain ⟨B,hB,hb⟩ := hm
  exact ⟨B,hB,hb.mono fun n hn => ⟨b,fun y hy => h1 y (hcov y hy),hn⟩⟩

theorem product_order_iff :
    ProductEstimates c N a β Z ↔ PeriodBounds c N a β Z := by
  refine ⟨fun h => weighted_periods (weighted_of_polynomial h.polynomial),?_⟩
  intro H k l D h
  exact CommonOrder.products h (H k l _ (isCompact_univ_pi h.compact) h.ordered)

end
end TargetReconstruction.UniformOrder
