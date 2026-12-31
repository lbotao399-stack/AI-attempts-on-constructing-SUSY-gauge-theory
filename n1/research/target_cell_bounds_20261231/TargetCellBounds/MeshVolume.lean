import TargetCellBounds.Place
import TargetCellBounds.FitLimit
import TargetCellBounds.UniformCells
import TargetCellBounds.JetWeight

/-! Bound canonical readings from fills on a compatible grid. Only the homogeneous fills require an upper estimate. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

variable {k M H : ℕ} {h : ℝ} {l u : Fin k → Space} {b : Factors k}
  {s : Fin k → Orders} {C E : ℝ} {z : ℂ}

def GridFills (M H : ℕ) (h : ℝ) (s : Fin k → Orders) (C E : ℝ)
    (b : Factors k) (z : ℂ) : Prop :=
  ∀ (j : Fin 4 → ZMod M) (q : Fin k → Index), Placed M h j q b →
    Certified H (fun i => reduce H (q i)) (fun i => jets (s i) (b i)) C E z

theorem GridFills.bound [NeZero H] [NeZero M] (A : GridFills M H h s C E b z)
    (hh : 0 < h) (hi : ∀ i μ, l i μ ≤ u i μ) (hs : Fits M h l u)
    (hb : InBox b (fun i => brick (l i) (u i))) (hc : 0 ≤ C) (hr : 1 ≤ E*C) :
    ‖z‖ ≤ (E*C)^k * ∏ i, jets (s i) (b i) := by
  obtain ⟨j,q,hq⟩ := place_uniform M hh hi hs
  have hp := fun i => jets_nonneg (s i) (b i)
  refine ((A j q (hq b hb)).bound hc hr hp).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (count_cells _))
    (Finset.prod_nonneg fun i _ => hp i)

end
end TargetReconstruction.Cells
