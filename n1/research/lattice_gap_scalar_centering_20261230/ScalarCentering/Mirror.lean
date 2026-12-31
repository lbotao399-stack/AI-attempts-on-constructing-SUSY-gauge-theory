import ScalarCentering.Marks

namespace ScalarCentering

variable {n m : ℕ} [NeZero n] [NeZero m]

theorem residue_value (z : ℤ) : ((residue n z).val : ℤ) = z % n := by
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  exact Int.toNat_of_nonneg (Int.emod_nonneg z hn)

def reflect (i : Axis) (j : ℤ) (y : Grid n) : Grid n :=
  Function.update y i (residue n (j - (y i).val))

theorem reflect_twice (i : Axis) (j : ℤ) (y : Grid n) :
    reflect i j (reflect i j y) = y := by
  ext k
  by_cases h : k = i
  · subst k
    simp only [reflect, Function.update_self]
    apply Nat.cast_injective (R := ℤ)
    rw [residue_value, residue_value, Int.sub_emod_emod, sub_sub_cancel,
      Int.emod_eq_of_lt (by omega) (by omega)]
  · simp [reflect, Function.update_of_ne h]

def mirror (n : ℕ) [NeZero n] (i : Axis) (j : ℤ) : Equiv.Perm (Grid n) where
  toFun := reflect i j
  invFun := reflect i j
  left_inv := reflect_twice i j
  right_inv := reflect_twice i j

omit [NeZero n] [NeZero m] in
/-- The residue in one cell is independent of the coarse representative. -/
theorem cell_val (y : Grid (n*m)) (i : Axis) :
    ((((tiles n m).symm y).2 i).val : ℤ) = (y i).val % (m : ℤ) := by
  obtain ⟨⟨x, r⟩, rfl⟩ := (tiles n m).surjective y
  rw [Equiv.symm_apply_apply]
  change ((r i).val : ℤ) = ((finProdFinEquiv (x i, r i)).val : ℤ) % (m : ℤ)
  rw [finProdFinEquiv_apply_val]
  push_cast
  rw [mul_comm (m : ℤ), Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt (by omega) (by omega)]

theorem cell_mirror (y : Grid (n*m)) (i : Axis) (j : ℤ) :
    ((tiles n m).symm (reflect i (j*m) y)).2 = reflect i 0 ((tiles n m).symm y).2 := by
  ext k
  apply Nat.cast_injective (R := ℤ)
  rw [cell_val]
  by_cases h : k = i
  · subst k
    simp only [reflect, Function.update_self, residue_value, cell_val, Nat.cast_mul]
    rw [Int.emod_emod_of_dvd _ (Int.dvd_mul_left _ _),
      Int.sub_emod (j * (m : ℤ)), Int.mul_emod_left]
  · simp only [reflect, Function.update_of_ne h, cell_val]

/-- A level-s link plane remains a link plane on all retained levels. -/
theorem link_alignment {X : Box} (hL : Odd X.L) {s t N : ℕ} (hs : s ≤ t)
    (ht : t ≤ N) {j : ℤ} (hj : Odd j) :
    ∃ k : ℤ, Odd k ∧ j * X.m s N = k * X.m t N := by
  refine ⟨j * (X.m s t : ℤ), hj.mul ((hL.pow : Odd (X.m s t)).natCast), ?_⟩
  have he : X.m s N = X.m s t * X.m t N := by
    unfold Box.m
    rw [← pow_add, show t - s + (N - t) = N - s by omega]
  rw [he, Nat.cast_mul, mul_assoc]

end ScalarCentering

#print axioms ScalarCentering.residue_value
#print axioms ScalarCentering.reflect_twice
#print axioms ScalarCentering.cell_val
#print axioms ScalarCentering.cell_mirror
#print axioms ScalarCentering.link_alignment
