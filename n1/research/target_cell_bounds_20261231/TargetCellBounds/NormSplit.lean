import CellPort

/-! An elementary normalized Cauchy–Schwarz bound for two reflected halves. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

theorem normalized_square {x y z A B C : ℝ} (e : B*C = A^2) (h : x^2 ≤ y*z) :
    (x/A)^2 ≤ (y/B)*(z/C) := by
  rw [div_pow,div_mul_div_comm,e]
  exact div_le_div_of_nonneg_right h (sq_nonneg A)

end
end TargetReconstruction.Cells
