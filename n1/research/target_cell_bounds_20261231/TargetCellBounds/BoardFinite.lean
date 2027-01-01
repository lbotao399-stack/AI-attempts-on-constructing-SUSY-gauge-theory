import TargetCellBounds.Torus

/-! Every function of periodic tilings with a finite alphabet is bounded at each fixed period. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
  {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ}


theorem finite_board (H : ℕ) [NeZero H] (Ty : T → X → Prop) [Finite X] :
    {a | Tiling H Ty a}.Finite := by
  let ext (f : Cell H → X) (n : Index) := f (reduce H n)
  refine (Set.finite_range ext).subset fun a ha => ?_
  exact ⟨fun p => a (rep p),funext fun n => at_mod ha n⟩

theorem board_bound (H : ℕ) [NeZero H] (Ty : T → X → Prop) [Finite X]
    (F : (Index → X) → ℝ) : ∃ B, ∀ a, Tiling H Ty a → F a ≤ B := by
  obtain ⟨B,hB⟩ := ((finite_board H Ty).image F).bddAbove
  exact ⟨B,fun a ha => hB ⟨a,ha,rfl⟩⟩

end
end TargetReconstruction.Cells
