import OriginalActualFlaggedCorrectionOwner851
import Mathlib.Tactic

/-! Each omitted correction label has actual repeated copies in
one restored connected component. Its original exponential
factorial divisor is therefore retained exactly once by the
physical merged-owner partition. -/
namespace XuGap.ActualFlaggedCorrectionOwner851
open scoped BigOperators
noncomputable section
variable {Site F R:Type}[Fintype F][Fintype R][DecidableEq Site]

def restoredOwnerRoster (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ):Finset (RestoredOwner B C m):=by
  classical exact Finset.univ.image (restoredOwner B C m)

def correctionCountAt (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)(r:R)(A:RestoredOwner B C m):ℕ:=by
  classical exact (Finset.univ.filter fun i:Fin (omittedMultiplicity B C m r)=>
    restoredOwner B C m (.inr ⟨r,i⟩)=A).card

omit [Fintype R] in theorem actualCorrectionCountAllOrZero (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)(r:R)
    (h:0<omittedMultiplicity B C m r)(A:RestoredOwner B C m):
    letI:=Classical.decEq (RestoredOwner B C m)
    correctionCountAt B C m r A=
      if restoredOwner B C m (.inr ⟨r,⟨0,h⟩⟩)=A then omittedMultiplicity B C m r else 0:=by
  classical
  have he:∀i:Fin (omittedMultiplicity B C m r),
      restoredOwner B C m (.inr ⟨r,i⟩)=restoredOwner B C m (.inr ⟨r,⟨0,h⟩⟩):=
    fun i=>actualRepeatedCorrectionOneOwner B C m ⟨r,i⟩ ⟨r,⟨0,h⟩⟩ rfl
  unfold correctionCountAt
  by_cases hA:restoredOwner B C m (.inr ⟨r,⟨0,h⟩⟩)=A
  · rw [if_pos hA]
    have hf:(Finset.univ.filter fun i:Fin (omittedMultiplicity B C m r)=>
        restoredOwner B C m (.inr ⟨r,i⟩)=A)=Finset.univ:=by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact iff_true_intro ((he i).trans hA)
    rw [hf,Finset.card_univ,Fintype.card_fin]
  · rw [if_neg hA]
    have hf:(Finset.univ.filter fun i:Fin (omittedMultiplicity B C m r)=>
        restoredOwner B C m (.inr ⟨r,i⟩)=A)=∅:=by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      exact fun hh=>hA ((he i).symm.trans hh)
    rw [hf,Finset.card_empty]

theorem actualCorrectionFactorialOnce (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)(r:R):
    ∏A∈restoredOwnerRoster B C m,(correctionCountAt B C m r A).factorial=
      (omittedMultiplicity B C m r).factorial:=by
  classical
  by_cases h:0<omittedMultiplicity B C m r
  · let A:=restoredOwner B C m (.inr ⟨r,⟨0,h⟩⟩)
    have hmem:A∈restoredOwnerRoster B C m:=by unfold restoredOwnerRoster A;exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    calc
      _=(correctionCountAt B C m r A).factorial:=by
        apply Finset.prod_eq_single A
        · intro X _ hx
          rw [actualCorrectionCountAllOrZero B C m r h X,if_neg (Ne.symm hx)]
          rfl
        · exact fun hn=>False.elim (hn hmem)
      _=_:=by
        rw [actualCorrectionCountAllOrZero B C m r h A,if_pos rfl]
  · have h0:omittedMultiplicity B C m r=0:=Nat.eq_zero_of_not_pos h
    have he:∀A:RestoredOwner B C m,correctionCountAt B C m r A=0:=by
      intro A
      unfold correctionCountAt
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact h (Nat.zero_lt_of_lt i.isLt)
    simp [he,h0]

end
end XuGap.ActualFlaggedCorrectionOwner851
#print axioms XuGap.ActualFlaggedCorrectionOwner851.actualCorrectionCountAllOrZero
#print axioms XuGap.ActualFlaggedCorrectionOwner851.actualCorrectionFactorialOnce
