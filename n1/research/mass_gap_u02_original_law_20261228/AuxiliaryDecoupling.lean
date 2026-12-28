import XuGap.AuxiliaryBasis
import XuGap.AuxiliaryEuler

/-!
# Exact factorization with no auxiliary source

Induct down in the number of original rows. The same Euler relation
holds on both sides, also when the first-copy form is singular.
-/

noncomputable section
open Matrix
namespace XuGap

variable {N m k : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

theorem jointWord_decoupled (o : I ≃ Fin N) (hn : 0 < N) (h : m*2 = N) (A E : CBlock I)
    (ha : Aᵀ = -A) (he : Eᵀ = -E) (B : Matrix (Fin k) I ℂ) :
    jointWord o A E B 0 =
      orderedPf (E.submatrix (pairedTail o h) (pairedTail o h)) * slotWord o A B := by
  generalize hd : N-k = d
  induction d using Nat.strong_induction_on generalizing k with
  | h d ih =>
    rcases lt_trichotomy k N with hk | hk | hk
    · have hs : (N:ℂ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk.ne')
      apply mul_left_cancel₀ hs
      rw [← jointWord_euler o hn A E ha he,mul_left_comm ((N:ℂ) - k),
        ← slotWord_euler o hn A ha,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact ih (N-(k+2)) (by omega) _ rfl
    · subst k
      exact firstCopy_calibration o hn h A E B
    rw [jointWord_excess o hn A E ha he B hk,slotWord_missing o hn A B (by omega),mul_zero]

end XuGap

#print axioms XuGap.jointWord_decoupled
