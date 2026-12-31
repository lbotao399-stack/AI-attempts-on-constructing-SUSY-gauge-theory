import TargetCellBounds.GridData
import TargetCellBounds.FreeMesh

/-! One common translation of the grid works for all four projections and all slots. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

variable {k M : ℕ} {h : ℝ} {l u : Fin k → Space} {b : Factors k}


theorem place_uniform (M : ℕ) [NeZero M] (hh : 0 < h)
    (hi : ∀ i μ, l i μ ≤ u i μ) (hs : Fits M h l u) :
    ∃ (j : Fin 4 → ZMod M) (q : Fin k → Index),
      ∀ b : Factors k, InBox b (fun i => brick (l i) (u i)) → Placed M h j q b := by
  choose j q hq using fun μ => place_axis M (l := fun i => l i μ) (u := fun i => u i μ)
    hh (fun i => hi i μ) (hs μ)
  refine ⟨j,fun i μ => q μ i,fun b hb i x hx μ => ?_⟩
  exact ⟨(hq μ i).1.trans_le (hb i hx μ).1,(hb i hx μ).2.trans_lt (hq μ i).2⟩

end
end TargetReconstruction.Cells
