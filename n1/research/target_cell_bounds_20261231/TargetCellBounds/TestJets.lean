import TargetCellBounds.JetWeight

/-! Remove polynomial position weights on a fixed compact and compare the derivative gauges in both directions. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap


theorem box_gauges {k : ℕ} {D : Box k} (hD : ∀ i, IsCompact (D i)) (s : Fin k → Orders) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Factors k, InBox u D →
      ∏ i, gauge (s i) (u i) ≤ C * ∏ i, jets (s i) (u i) := by
  choose R hR hb using fun i => local_bounds (hD i)
  let L (i : Fin k) := (R i)^((s i).sup Prod.fst)
  have hL (i : Fin k) : 0 ≤ L i := pow_nonneg (zero_le_one.trans (hR i)) _
  refine ⟨∏ i, L i,Finset.prod_nonneg (fun i _ => hL i),fun u hu => ?_⟩
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun i _ => apply_nonneg _ _)
    (fun i _ => gauge_local (hR i) (hb i) (s i) (hu i))

end
end TargetReconstruction.Cells
