import XuGap.WardGramPivot
import XuGap.WardGramDrop

/-!
# Square of every ordered equation word

Both sides are polynomials. No division by the vacuum and no
nondegeneracy assumption on the skew kernel occur in the proof.
-/

noncomputable section
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.WardGram

variable {N k : ℕ} [NeZero N] (A : Kernel N)

theorem pair_step (s : Skew A) (ih : ∀ g : Rows N k, Formula A g)
    (f : Rows N (k+2)) (h : gram A f (left k) (right k) ≠ 0) : Formula A f :=
  recover A f (pivot A f) (by rw [pivot_det]; exact one_ne_zero)
    (cleared A s _ (pivot_cleared A f s h) ih)

theorem advance_two (s : Skew A) (ih : ∀ g : Rows N k, Formula A g)
    (f : Rows N (k+2)) : Formula A f := by
  by_cases c : ∀ i ≠ left k, gram A f i (right k) = 0
  · exact cleared A s f c ih
  push_neg at c
  obtain ⟨i, _, hi⟩ := c
  have hn : right k ≠ i := by
    intro e
    exact hi (e ▸ gram_zero A f s (right k))
  apply swapped A f (left k) i
  apply pair_step A s ih
  rw [gram_entry,Function.comp_apply,Function.comp_apply,Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (left_ne k).symm hn,← gram_entry]
  exact hi

theorem equation_square (e : Even N) (s : Skew A) (k : ℕ) :
    ∀ f : Rows N k, Formula A f := by
  induction k using Nat.twoStepInduction with
  | zero =>
    intro f
    have h : changeRows A f = fun i : Fin 0 => (Fin.elim0 i : Row N) := by
      funext i; exact Fin.elim0 i
    rw [Formula,value,h,Matrix.det_fin_zero,one_mul]
    rfl
  | one =>
    intro f
    have h : ¬ (1 ≤ N ∧ (N-1)%2 = 0) := by
      obtain ⟨n,rfl⟩ := e
      omega
    rw [Formula,value,word_empty_degree _ _ h,Matrix.det_fin_one,gram_zero A f s]
    norm_num
  | more k ih _ => exact advance_two A s ih

#print axioms XuGap.WardGram.pair_step
#print axioms XuGap.WardGram.advance_two
#print axioms XuGap.WardGram.equation_square

end XuGap.WardGram
