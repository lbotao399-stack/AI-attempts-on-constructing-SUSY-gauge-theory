import XuGap.SourceEnds
import XuGap.BlockShuffle

/-!
# A common orientation for every even number of insertions

Group the ordered insertion rows by twos. Use any bijection
between the insertion pairs plus residual pairs and the original
pair labels. Replacing this bijection permutes whole pairs, so it
has sign one. The same orientation works at every degree.
-/

noncomputable section
open Equiv Matrix
namespace XuGap

variable {L P Q : Type*}

def groupedSlots (e : (L ⊕ P) ≃ Q) :
    (Paired L ⊕ Paired P) ≃ Paired Q :=
  (sumProdDistrib L P (Fin 2)).symm.trans (prodCongr e (Equiv.refl _))

theorem groupedSlots_inl (e : (L ⊕ P) ≃ Q) (k : L) (i : Fin 2) :
    groupedSlots e (Sum.inl (k,i)) = (e (Sum.inl k),i) := rfl

theorem groupedSlots_inr (e : (L ⊕ P) ≃ Q) (p : P) (i : Fin 2) :
    groupedSlots e (Sum.inr (p,i)) = (e (Sum.inr p),i) := rfl

theorem groupedSlots_trans (e f : (L ⊕ P) ≃ Q) :
    (groupedSlots e).symm.trans (groupedSlots f) =
      blockShuffle ((e.symm.trans f : Perm Q), fun _ => (1 : Perm (Fin 2))) := by
  apply Equiv.ext
  rintro ⟨q,i⟩
  obtain ⟨l|p,rfl⟩ := e.surjective q
  · rw [← groupedSlots_inl e, Equiv.trans_apply, Equiv.symm_apply_apply, groupedSlots_inl,
      groupedSlots_inl, blockShuffle_apply, Equiv.trans_apply, e.symm_apply_apply]
    rfl
  · rw [← groupedSlots_inr e, Equiv.trans_apply, Equiv.symm_apply_apply, groupedSlots_inr,
      groupedSlots_inr, blockShuffle_apply, Equiv.trans_apply, e.symm_apply_apply]
    rfl

variable [Fintype Q] [DecidableEq Q]

theorem groupedSlots_weight (e f : (L ⊕ P) ≃ Q) :
    permutationWeight ((groupedSlots e).symm.trans (groupedSlots f)) = 1 := by
  rw [groupedSlots_trans, blockShuffle_weight]
  simp [permutationWeight]

def groupedTop [Fintype L] [Fintype P] (e : (L ⊕ P) ≃ Q)
    (A : CBlock (Paired Q)) (B : Matrix (Paired L) (Paired Q) ℂ) : ℂ :=
  sourceTop (groupedSlots e) A B

theorem groupedTop_independent [Fintype L] [Fintype P] (e f : (L ⊕ P) ≃ Q)
    (A : CBlock (Paired Q)) (B : Matrix (Paired L) (Paired Q) ℂ) :
    groupedTop e A B = groupedTop f A B := by
  rw [groupedTop, groupedTop, sourceTop_signed _ (groupedSlots f), groupedSlots_weight, one_mul]

theorem groupedTop_vacuum [Fintype L] [IsEmpty L] (A : CBlock (Paired Q))
    (B : Matrix (Paired L) (Paired Q) ℂ) :
    groupedTop (emptySum L Q) A B = orderedPf A := by
  have he : groupedSlots (emptySum L Q) = emptySum (Paired L) (Paired Q) := by
    apply Equiv.ext
    rintro (⟨l,i⟩|⟨q,i⟩)
    · exact isEmptyElim l
    · rfl
  rw [groupedTop, he, sourceTop_vacuum]

theorem groupedTop_saturated [Fintype P] [IsEmpty P] (A B : CBlock (Paired Q)) :
    groupedTop (sumEmpty Q P) A B = B.det := by
  have he : groupedSlots (sumEmpty Q P) = sumEmpty (Paired Q) (Paired P) := by
    apply Equiv.ext
    rintro (⟨q,i⟩|⟨p,i⟩)
    · rfl
    · exact isEmptyElim p
  rw [groupedTop, he, sourceTop_saturated]

end XuGap

#print axioms XuGap.groupedSlots_inl
#print axioms XuGap.groupedSlots_inr
#print axioms XuGap.groupedSlots_trans
#print axioms XuGap.groupedSlots_weight
#print axioms XuGap.groupedTop_independent
#print axioms XuGap.groupedTop_vacuum
#print axioms XuGap.groupedTop_saturated
