import TargetCellBounds.Torus

/-! Index shifts and reflections permute the finite torus, including the half-period seams. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
  {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ}

theorem shift_at (ha : Tiling H Ty a) (q : Index) (x : Cell H) :
    a (rep x + q) = a (rep (x + reduce H q)) := by
  apply at_equal ha
  rw [reduce_rep]
  have e : reduce H (rep x + q) = reduce H (rep x) + reduce H q := by
    funext μ
    simp [reduce]
  rw [e,reduce_rep]

def reflect {H : ℕ} (μ : Fin 4) (x : Cell H) : Cell H :=
  fun ν => if ν = μ then -1 - x ν else x ν

theorem reflect_twice {H : ℕ} (μ : Fin 4) (x : Cell H) : reflect μ (reflect μ x) = x := by
  funext ν
  by_cases e : ν = μ <;> simp [reflect,e]

def mirror (H : ℕ) (μ : Fin 4) : Equiv.Perm (Cell H) :=
  ⟨reflect μ,reflect μ,reflect_twice μ,reflect_twice μ⟩

theorem flip_at (ha : Tiling H Ty a) (μ : Fin 4) (x : Cell H) :
    a (flipCell μ (rep x)) = a (rep (mirror H μ x)) := by
  apply at_equal ha
  rw [reduce_rep]
  change reduce H (flipCell μ (rep x)) = reflect μ x
  funext ν
  by_cases e : ν = μ <;> simp [flipCell,reduce,rep,reflect,e]

end
end TargetReconstruction.Cells
