import LiteralPatch.Original

/-! All incidence and counting take place on the lifted box. A terminal coordinate stays fixed in the total successor function. Its edge is excluded from every cost. -/
namespace XuGap.AxialSupply
noncomputable section
open scoped BigOperators

open Function (update)
variable {p : ℕ}

abbrev Box (p : ℕ) := Fin 4 → Fin p

def room (x : Box p) (i : Fin 4) := (x i).val + 1 < p

def increase (t : Fin p) : Fin p := if h : t.val + 1 < p then ⟨t.val+1,h⟩ else t

def up (x : Box p) (i : Fin 4) := update x i (increase (x i))

theorem rise {x : Box p} {i : Fin 4} (h : room x i) :
    (up x i i).val = (x i).val + 1 := by
  unfold room at h
  simp [up,increase,h]

theorem stay (x : Box p) {i j : Fin 4} (h : i ≠ j) : up x j i = x i := by
  simp [up,h]

theorem free (x : Box p) {i j : Fin 4} (h : i ≠ j) :
    room (up x j) i ↔ room x i := by rw [room,stay x h,room]

theorem square (x : Box p) {i j : Fin 4} (h : i ≠ j) :
    up (up x i) j = up (up x j) i := by
  unfold up
  rw [Function.update_of_ne h,Function.update_of_ne h.symm,Function.update_comm h]

end
end XuGap.AxialSupply
#print axioms XuGap.AxialSupply.Box
#print axioms XuGap.AxialSupply.room
#print axioms XuGap.AxialSupply.increase
#print axioms XuGap.AxialSupply.up
#print axioms XuGap.AxialSupply.rise
#print axioms XuGap.AxialSupply.stay
#print axioms XuGap.AxialSupply.free
#print axioms XuGap.AxialSupply.square
