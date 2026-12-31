import ChargeLimit.MinorPhysical

/-! At period at least three the eight signed neighbors of a point
are distinct. This part would fail on periods one and two. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Pressure
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}

abbrev Direction := Fin 4 × Bool

def offset (N : ℕ+) (d : Direction) : Lattice N :=
  if d.2 then unitStep d.1 else -unitStep d.1

lemma one_nonzero (hN : 3 ≤ N.val) : (1 : ZMod N.val) ≠ 0 := by
  intro h
  have e := congrArg ZMod.val h
  rw [ZMod.val_one'' (by omega),ZMod.val_zero] at e
  contradiction

lemma one_ne_negative (hN : 3 ≤ N.val) : (1 : ZMod N.val) ≠ -1 := by
  intro h
  have h2 : ((2:ℕ) : ZMod N.val) = 0 := by
    rw [show 2 = 1+1 from rfl,Nat.cast_add,Nat.cast_one,← eq_neg_iff_add_eq_zero]
    exact h
  have e := congrArg ZMod.val h2
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),ZMod.val_zero] at e
  contradiction

lemma offset_index (hN : 3 ≤ N.val) (d : Direction) (i : Fin 4) :
    offset N d i ≠ 0 ↔ d.1 = i := by
  rcases d with ⟨j,b⟩
  by_cases h : j = i
  · cases b <;> simp [offset,unitStep,h,one_nonzero hN]
  cases b <;> simp [offset,unitStep,h,Ne.symm h]

theorem offset_injective (hN : 3 ≤ N.val) : Function.Injective (offset N) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have e : i = j := (offset_index hN (i,s) j).mp
    (by rw [h]; exact (offset_index hN (j,t) j).mpr rfl)
  subst j
  have he := congrFun h i
  cases s <;> cases t <;> simp [offset,unitStep,one_ne_negative hN,(one_ne_negative hN).symm] at he ⊢

end ChargeLimit.Pressure
