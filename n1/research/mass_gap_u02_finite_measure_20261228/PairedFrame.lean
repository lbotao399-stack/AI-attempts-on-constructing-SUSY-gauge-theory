import XuGap.PfaffianCriterion

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Evaluating a skew form on a paired coordinate frame

Take the rows in the order specified by the permutation.
Every even slot pairs positively with the next one.
-/

variable {N k : ℕ} [NeZero N] (A : Kernel N) (σ : SlotPerm N)

def PairedFrame (A : Kernel N) (σ : SlotPerm N) :=
  ∀ k, Even k → k + 2 ≤ N →
    A (σ (posAt N k)) = basisRow (σ (posAt N (k+1)))

def initialRows (σ : SlotPerm N) (k : ℕ) : Rows N k :=
  fun j => basisRow (σ (posAt N j.val))

theorem initial_append (k : ℕ) :
    initialRows σ (k+2) = appendRows (initialRows σ k) (basisRow (σ (posAt N k)))
      (basisRow (σ (posAt N (k+1)))) := by
  funext a
  refine Fin.addCases ?_ ?_ a
  · intro i
    rw [append_left]
    rfl
  · intro i
    rw [append_right]
    fin_cases i <;> rfl

theorem initial_ne (t : k+2 ≤ N) (i : Fin k) :
    initialRows σ k i (σ (posAt N k)) = 0 := by
  have h : posAt N i.val ≠ posAt N k := by
    intro e
    have g := congrArg Fin.val e
    rw [posAt_val (by omega : i.val < N),posAt_val (by omega : k < N)] at g
    omega
  exact if_neg (σ.injective.ne h)

theorem paired_step (s : Skew A) (p : PairedFrame A σ) (e : Even k) (t : k+2 ≤ N) :
    orderedWord N (k+2) A (initialRows σ (k+2)) = orderedWord N k A (initialRows σ k) := by
  rw [initial_append,← p k e t,ordered_contact_all A _ s]
  simp only [initial_ne σ t,zero_mul,sum_const_zero,sub_zero,basisRow,if_true,one_mul]

theorem paired_initial (s : Skew A) (p : PairedFrame A σ) (e : Even k) (t : k ≤ N) :
    orderedWord N k A (initialRows σ k) = pfaffianOrdered N A := by
  obtain ⟨j,rfl⟩ := e
  induction j with
  | zero =>
    unfold pfaffianOrdered
    have h : initialRows σ 0 = (fun j => Fin.elim0 j) := by
      funext j
      exact Fin.elim0 j
    rw [show 0+0 = (0 : ℕ) by rfl,h]
  | succ j ih =>
    rw [show j.succ+j.succ = j+j+2 by omega,
      paired_step A σ s p ⟨j,rfl⟩ (by omega)]
    exact ih (by omega)

theorem paired_eval (s : Skew A) (p : PairedFrame A σ) (e : Even N) :
    pfaffianOrdered N A = orientation σ := by
  have h : initialRows σ N = (fun j => basisRow (σ j)) := by
    funext j
    exact congrArg (fun b => basisRow (σ b)) (posAt_index j)
  rw [← paired_initial A σ s p e le_rfl,h,top_word]

#print axioms XuGap.OriginalMeasure.initial_append
#print axioms XuGap.OriginalMeasure.initial_ne
#print axioms XuGap.OriginalMeasure.paired_step
#print axioms XuGap.OriginalMeasure.paired_initial
#print axioms XuGap.OriginalMeasure.paired_eval

end XuGap.OriginalMeasure
