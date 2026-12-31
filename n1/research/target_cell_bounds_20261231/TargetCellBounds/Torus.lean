import CellPort

/-! Use finite representatives of the periodic board with any positive even number of cells per axis. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

abbrev Index := Fin 4 → ℤ
abbrev Cell (H : ℕ) := Fin 4 → ZMod (2*H)

def reduce (H : ℕ) (n : Index) : Cell H := fun μ => n μ
def rep {H : ℕ} (x : Cell H) : Index := fun μ => (x μ).val

variable {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
  {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ}

theorem cells_card (H : ℕ) [NeZero H] : Fintype.card (Cell H) = (2*H)^4 := by
  simp [Cell,ZMod.card]

theorem rep_reduce (n : Index) (μ : Fin 4) :
    rep (reduce H n) μ = n μ % (2 * H : ℤ) := by
  rw [rep,reduce,ZMod.val_intCast]
  norm_num

theorem reduce_rep (x : Cell H) : reduce H (rep x) = x := by
  funext μ
  simp [reduce,rep]

theorem at_mod (ha : Tiling H Ty a) (n : Index) : a (rep (reduce H n)) = a n := by
  rw [← ha.per (rep (reduce H n)) (fun μ => n μ / (2 * H))]
  congr 1
  funext μ
  rw [rep_reduce]
  exact Int.emod_add_mul_ediv _ _

theorem at_equal (ha : Tiling H Ty a) {n p : Index} (e : reduce H n = reduce H p) :
    a n = a p :=
  (at_mod ha n).symm.trans ((congrArg (fun x => a (rep x)) e).trans (at_mod ha p))

end
end TargetReconstruction.Cells
