import ExactContacts.Wick

/-! # The occurrence-indexed recursion of the lattice order map -/

noncomputable section
namespace ExactContacts
variable {X : Type}

/-- Position, not value, determines both the deletion and its sign. -/
theorem cut_erase (r : X → ℂ) (l : List X) :
    cut (fun _ => true) r (letters l) =
      ∑ j : Fin l.length, ((-1 : ℂ) ^ j.val * r l[j]) • letters (l.eraseIdx j) := by
  induction l with
  | nil => simp [letters_nil, cut_one]
  | cons x l ih =>
    rw [letters_cons, cut_cons, ih]
    erw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, pow_zero, one_mul, List.eraseIdx_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ, letters_cons, pow_succ,
      pass, ↓reduceIte, Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    change (-1 : ℂ) * ((-1) ^ j.val * r l[j]) = (-1) ^ j.val * -1 * r l[j]
    ring

theorem slots_supported (D : X → X → ℂ) : Supported (fun _ => true) D := by
  constructor
  · intro x y h; contradiction
  · intro x h; contradiction

theorem wick_erase (D : X → X → ℂ) (x : X) (l : List X) :
    wick (fun _ => true) D (letters (x :: l)) =
      FreeAlgebra.ι ℂ x * wick (fun _ => true) D (letters l) -
      ∑ j : Fin l.length, ((-1 : ℂ) ^ j.val * D x l[j]) •
        wick (fun _ => true) D (letters (l.eraseIdx j)) := by
  rw [letters_cons, wick_cons, cut_wick (slots_supported D) ((slots_supported D).row x),
    cut_erase, map_sum]
  simp only [map_smul]

end ExactContacts
