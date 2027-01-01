import TargetCellBounds.TestShift

/-! Move the center of each compact support into the fundamental cube at a fixed positive period. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

def cube (B : ℝ) : Set Space := {x | ∀ μ : Fin 4, |x μ| ≤ B}

def boxAt (x : Space) (B : ℝ) : Set Space :=
  {y | ∀ μ : Fin 4, |y μ - x μ| ≤ B}

theorem center_mod {d : ℝ} (hd : 0 < d) (x : Space) :
    ∃ n : Winding, ∀ μ, 0 ≤ x μ - d * (n μ : ℝ) ∧ x μ - d * (n μ : ℝ) < d := by
  refine ⟨fun μ => ⌊x μ/d⌋,fun μ => ?_⟩
  have h₁ := (le_div_iff₀ hd).mp (Int.floor_le (x μ/d))
  have h₂ := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x μ/d))
  dsimp only
  constructor <;> linarith

theorem cube_closed (B : ℝ) : IsClosed (cube B) := by
  rw [show cube B = ⋂ μ : Fin 4, {x : Space | |x μ| ≤ B} from by ext; simp [cube]]
  exact isClosed_iInter fun μ => isClosed_le (by fun_prop) continuous_const

theorem cube_compact (B : ℝ) : IsCompact (cube B) := by
  have h : cube B = WithLp.ofLp ⁻¹' Set.pi univ (fun _ : Fin 4 => Icc (-B) B) := by
    ext x
    simp only [cube,mem_setOf_eq,mem_preimage,Set.mem_pi,mem_univ,true_implies,mem_Icc,abs_le]
  rw [h]
  exact (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

end
end TargetReconstruction.Cells
