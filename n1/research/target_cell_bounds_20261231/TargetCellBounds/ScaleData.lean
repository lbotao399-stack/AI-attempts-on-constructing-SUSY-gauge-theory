import TargetCellBounds.ShiftCost
import TargetCellBounds.OrderFromJets

/-! At fixed physical length only, translate estimates from one compact box to every tuple of centers. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

variable {k : ℕ} {l : Fin k → Paper.Field} {r : Regulator}
  {c : SU2 → ℝ} {s : Fin k → Orders} {u : Factors k}

theorem fixed_translation {R : ℕ → Regulator} {B C d : ℝ} (hC : 0 ≤ C)
    (hd : ∀ᶠ n in atTop, lengthOf (R n) = d)
    (h : ∀ᶠ n in atTop, CubeBound (R n) c l s B C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ (x : Fin k → Space) (b : Factors k),
      InBox b (fun i => boxAt (x i) B) →
      ‖physicalWord (R n) c l (fun i => b i)‖ ≤ A * ∏ i, jets (s i) (b i) := by
  obtain ⟨A,hA,h'⟩ := uniform_cube (c := c) (l := l) (d := d) (B := B) s hC
  refine ⟨A,hA,?_⟩
  filter_upwards [hd,h] with n hn ht
  exact h' (R n) hn ht

end
end TargetReconstruction.Cells
