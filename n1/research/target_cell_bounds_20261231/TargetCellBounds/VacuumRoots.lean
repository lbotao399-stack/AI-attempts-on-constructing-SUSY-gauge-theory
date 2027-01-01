import TargetCellBounds.Torus

/-! Cancellation of a per-cell vacuum scale against an undivided filled-cell estimate. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

theorem root_scale {A D L C E W : ℝ} {v : ℕ}
    (hl : 0 < L) (hc : 0 ≤ C)
    (hw : 0 ≤ W) (hm : L*A ≤ (C*W)^v) (hv : 1 ≤ E^v * (L*D)) :
    A ≤ D * ((E*C)*W)^v := by
  apply le_of_mul_le_mul_left _ hl
  calc
    L*A ≤ (C*W)^v := hm
    _ ≤ (E^v * (L*D)) * (C*W)^v := le_mul_of_one_le_left (by positivity) hv
    _ = L * (D * ((E*C)*W)^v) := by rw [mul_assoc E,mul_pow E]; ring

end
end TargetReconstruction.Cells
