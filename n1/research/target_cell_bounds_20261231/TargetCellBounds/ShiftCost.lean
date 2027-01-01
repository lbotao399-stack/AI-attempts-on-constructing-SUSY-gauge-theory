import TargetCellBounds.Wrap

/-! The uniform cost across translated tests may still depend on the fixed period. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

variable {k : ℕ} {l : Fin k → Paper.Field} {r : Regulator}
  {c : SU2 → ℝ} {s : Fin k → Orders} {u : Factors k}


def CubeBound (r : Regulator) (c : SU2 → ℝ) (l : Fin k → Paper.Field)
    (s : Fin k → Orders) (B C : ℝ) : Prop :=
  ∀ u : Factors k, InBox u (fun _ => cube (lengthOf r+B)) →
    ‖physicalWord r c l (fun i => u i)‖ ≤ C * ∏ i, gauge (s i) (u i)

theorem uniform_cube {B C d : ℝ} (s : Fin k → Orders) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r : Regulator, lengthOf r = d → CubeBound r c l s B C →
      ∀ (x : Fin k → Space) (u : Factors k), InBox u (fun i => boxAt (x i) B) →
        ‖physicalWord r c l (fun i => u i)‖ ≤ A * ∏ i, jets (s i) (u i) := by
  obtain ⟨L,hL,hl⟩ := box_gauges (k := k) (fun _ => cube_compact (d+B)) s
  refine ⟨C*L,mul_nonneg hC hL,fun r hr h x u hu => wrap_uniform ?_ x hu⟩
  intro v hv
  rw [mul_assoc]
  rw [← hr] at hl
  exact (h v hv).trans (mul_le_mul_of_nonneg_left (hl v hv) hC)

end
end TargetReconstruction.Cells
