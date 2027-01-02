import TargetThinAnnihilator.Excision

/-! Only tests independent of every listed coordinate survive excision. Duplicate coordinates and their ordering are immaterial. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
def freeOf (s : List n) (W : Grass n) : Prop :=
  ∀ i ∈ s, Paper.subst (Paper.drop i) W = W

theorem free_excise (s : List n) (W : Grass n) : freeOf s (excise s W) := by
  intro i
  induction s with
  | nil => simp
  | cons j s ih =>
    rw [List.mem_cons, excise_cons]
    rintro (rfl|hi)
    · exact drop_twice _ _
    · rw [drop_exchange, ih hi]

theorem excise_free {s : List n} {W : Grass n} (h : freeOf s W) : excise s W = W := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [excise_cons, ih (fun j hj => h j (List.mem_cons_of_mem _ hj)), h i List.mem_cons_self]

theorem full_zero (s : List n) (Y : Grass n) :
    full s Y = 0 ↔ ∀ W, freeOf s W → berezinOn (Y * W) = 0 := by
  constructor
  · intro h W hw
    rw [← excise_free hw, ← transpose_full, h, zero_mul, map_zero]
  · intro h
    apply berezin_nondegenerate
    intro W
    rw [transpose_full, h _ (free_excise s W)]

theorem full_full (s : List n) (Y : Grass n) :
    full s (full s Y) = full s Y := by
  apply sub_eq_zero.mp
  apply berezin_nondegenerate
  intro W
  rw [sub_mul, map_sub, transpose_full, transpose_full, excise_free (free_excise s W),
    transpose_full, sub_self]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.freeOf
#print axioms TargetThinAnnihilator.free_excise
#print axioms TargetThinAnnihilator.excise_free
#print axioms TargetThinAnnihilator.full_zero
#print axioms TargetThinAnnihilator.full_full
