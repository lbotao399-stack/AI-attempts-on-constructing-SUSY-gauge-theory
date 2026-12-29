import XuGap.WardIncidence
import Mathlib.Algebra.BigOperators.Fin

/-! # The ordered sum over literal positions, including coincident rows -/

noncomputable section
namespace XuGap.Measured

open Finset
variable {I R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

theorem mark_positions (a : I → R) (u : List I → E) (l : List I) :
    mark a u l = ∑ j : Fin l.length,
      ((-1 : R) ^ j.val * a (l.get j)) • u (l.eraseIdx j.val) := by
  induction l generalizing u with
  | nil => simp [mark]
  | cons i l ih =>
    rw [mark, ih]
    erw [Fin.sum_univ_succ (n := l.length)]
    simp only [Fin.val_zero, pow_zero, List.get_cons_zero, one_mul, List.eraseIdx_zero,
      Fin.val_succ, List.get_cons_succ', List.tail_cons, List.eraseIdx_cons_succ,
      pow_succ, mul_neg_one, neg_mul, neg_smul, sum_neg_distrib, sub_eq_add_neg]

theorem mark_necessary (a : I → R) (u : List I → E) (l : List I)
    (h : mark a u l ≠ 0) :
    ∃ j : Fin l.length, a (l.get j) ≠ 0 ∧ u (l.eraseIdx j.val) ≠ 0 := by
  by_contra! hn
  apply h
  rw [mark_positions]
  apply sum_eq_zero
  intro j _
  by_cases hj : a (l.get j) = 0
  · rw [hj, mul_zero, zero_smul]
  · rw [hn j hj, smul_zero]

#print axioms XuGap.Measured.mark_positions
#print axioms XuGap.Measured.mark_necessary

end XuGap.Measured
