import TargetProductPeriods.WeightLimit
import TargetProductPeriods.JointCompact
import CellPort

/-! Unweighted derivative seminorms dominate the fixed finite lists on each compact box. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

theorem local_bounds {D : Set Space} (hD : IsCompact D) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x ∈ D, ‖x‖ ≤ R := by
  obtain ⟨B,hB⟩ := hD.isBounded.exists_norm_le
  exact ⟨max 1 B,le_max_left _ _,fun x hx => (hB x hx).trans (le_max_right _ _)⟩

end
end TargetReconstruction.Cells
