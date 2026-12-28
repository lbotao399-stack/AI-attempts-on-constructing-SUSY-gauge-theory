import XuGap.PairRecurrence
import XuGap.ChangedRows

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Full source congruence by descending in degree
-/

variable {N k : ℕ} [NeZero N] (A T : Kernel N) (s : Skew A)
include s

theorem congruence_step (f : Rows N k) (lt : k < N)
    (ih : ∀ g : Rows N (k+2), orderedWord N (k+2) (Tᵀ * A * T) (changeRows T g) =
      orderedWord N (k+2) A g * T.det) :
    orderedWord N k (Tᵀ * A * T) (changeRows T f) = orderedWord N k A f * T.det := by
  have h := transport_pair (Tᵀ * A * T) (changeRows T f) T (A*T)
  rw [← mul_assoc Tᵀ A T,restore_pair _ _ (skew_congruence A T s)] at h
  have ne : (N:ℂ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast lt.ne')
  apply mul_left_cancel₀ ne
  rw [← h,← mul_assoc,← restore_pair A f s,sum_mul]
  apply sum_congr rfl
  intro b _
  rw [← ih,change_append,change_basis]
  rfl

theorem word_congruence (f : Rows N k) :
    orderedWord N k (Tᵀ * A * T) (changeRows T f) = orderedWord N k A f * T.det := by
  generalize e : N - k = m
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    rcases lt_trichotomy k N with t|t|t
    · exact congruence_step A T s f t (fun g => ih (N-(k+2)) (by omega) g rfl)
    · subst k
      exact highest_change A T f
    · have emp : ¬(k ≤ N ∧ (N-k)%2 = 0) := by omega
      rw [word_empty_degree _ _ emp,word_empty_degree _ _ emp,zero_mul]

theorem pfaffian_congruence :
    pfaffianOrdered N (Tᵀ * A * T) = pfaffianOrdered N A * T.det := by
  let e : Rows N 0 := fun j => Fin.elim0 j
  have h := word_congruence A T s e
  rw [show changeRows T e = e from funext (fun j => Fin.elim0 j)] at h
  exact h

#print axioms XuGap.OriginalMeasure.congruence_step
#print axioms XuGap.OriginalMeasure.word_congruence
#print axioms XuGap.OriginalMeasure.pfaffian_congruence

end XuGap.OriginalMeasure
