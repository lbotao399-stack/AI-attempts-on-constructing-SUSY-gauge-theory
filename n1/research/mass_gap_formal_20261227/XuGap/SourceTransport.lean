import XuGap.PhysicalSource
import XuGap.SourceRank

/-!
# Changing the storage coordinates of an insertion

Transport both the slot assignment and the column labels. The two
ordering changes cancel in the permutation sign.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {I J K P : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype P]
  [DecidableEq I] [DecidableEq J]

theorem sourceTop_reindex (d : I ≃ J) (e : (K ⊕ Paired P) ≃ I)
    (A : CBlock J) (B : Matrix K J ℂ) :
    sourceTop e (A.submatrix d d) (B.submatrix id d) = sourceTop (e.trans d) A B := by
  rw [sourceTop, sourceTop]
  congr 1
  apply Fintype.sum_equiv d.permCongr
  intro σ
  simp only [permutationWeight, Perm.sign_permCongr, sourceWord, linearWord, pairingWord,
    trans_apply, permCongr_apply, d.symm_apply_apply, submatrix_apply, id_eq]

variable {L : Type*} [Fintype L] {n : ℕ} [NeZero n]

theorem orderedInsertion_slots (e : (L ⊕ P) ≃ MajoranaPairs n)
    (A : CBlock (FullSlot n)) (B : Matrix (Paired L) (FullSlot n) ℂ) :
    orderedInsertion e A B =
      sourceTop ((groupedSlots e).trans (physicalOrder n)) A B :=
  sourceTop_reindex _ _ _ _

theorem orderedInsertion_unsaturated [DecidableEq L] [DecidableEq P]
    (e : (L ⊕ P) ≃ MajoranaPairs n) (A : CBlock (FullSlot n)) (ha : Aᵀ = -A)
    (B : Matrix (Paired L) (FullSlot n) ℂ)
    (hl : Fintype.card (Paired L) < Module.finrank ℂ (LinearMap.ker A.mulVecLin)) :
    orderedInsertion e A B = 0 := by
  rw [orderedInsertion_slots]
  exact sourceTop_unsaturated _ A ha B hl

end XuGap

#print axioms XuGap.sourceTop_reindex
#print axioms XuGap.orderedInsertion_slots
#print axioms XuGap.orderedInsertion_unsaturated
