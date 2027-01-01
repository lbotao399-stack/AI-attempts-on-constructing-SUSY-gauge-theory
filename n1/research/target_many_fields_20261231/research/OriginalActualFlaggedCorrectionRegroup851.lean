import OriginalActualFlaggedCorrectionFactorial851
import Mathlib.Tactic

/-! Exact original §12.2 restoration regrouping. Each original flagged
occurrence and each indexed repeat of an omitted regular cluster
has one and only one restored owner. Its numerator and scalar factorial
are regrouped independently, allowing the numerator even exterior
monoid to contain zero or noninvertible elements. -/
namespace XuGap.ActualFlaggedCorrectionOwner851
open scoped BigOperators
noncomputable section
variable {Site F R M:Type}[Fintype F][Fintype R][DecidableEq Site][CommMonoid M]

def occurrenceNumerator (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)
    (a:F→M)(b:R→M)(o:Occurrence B C m):M:=Sum.elim a (fun c=>b c.1) o

def ownerOccurrences (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)
    (A:RestoredOwner B C m):Finset (Occurrence B C m):=by
  classical exact Finset.univ.filter (fun o=>restoredOwner B C m o=A)

def restoredNumerator (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)
    (a:F→M)(b:R→M)(A:RestoredOwner B C m):M:=
  ∏o∈ownerOccurrences B C m A,occurrenceNumerator B C m a b o

def restoredFactorial (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)
    (A:RestoredOwner B C m):ℕ:=
  ∏r:R,(correctionCountAt B C m r A).factorial

theorem ownerOccurrenceCover (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ):
    letI:=Classical.decEq (Occurrence B C m)
    (restoredOwnerRoster B C m).biUnion (ownerOccurrences B C m)=Finset.univ:=by
  classical
  letI:DecidableEq (Occurrence B C m):=Classical.decEq _
  ext o
  constructor
  · intro _;exact Finset.mem_univ _
  · intro _
    refine Finset.mem_biUnion.mpr ⟨restoredOwner B C m o,?_,?_⟩
    · unfold restoredOwnerRoster;exact Finset.mem_image.mpr ⟨o,Finset.mem_univ _,rfl⟩
    · unfold ownerOccurrences;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩

theorem ownerOccurrenceDisjoint (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)
    (A A':RestoredOwner B C m)(h:A≠A'):
    Disjoint (ownerOccurrences B C m A) (ownerOccurrences B C m A'):=by
  classical
  apply Finset.disjoint_left.mpr
  intro o ho ho'
  have e:(restoredOwner B C m o)=A:=(Finset.mem_filter.mp ho).2
  have e':(restoredOwner B C m o)=A':=(Finset.mem_filter.mp ho').2
  exact h (e.symm.trans e')

theorem actualRestoredNumeratorRegroup (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)(a:F→M)(b:R→M):
    (∏A∈restoredOwnerRoster B C m,restoredNumerator B C m a b A)=
      (∏f:F,a f)*(∏r:R,(b r)^(omittedMultiplicity B C m r)):=by
  classical
  letI:DecidableEq (Occurrence B C m):=Classical.decEq _
  calc
    _=∏o∈(restoredOwnerRoster B C m).biUnion (ownerOccurrences B C m),occurrenceNumerator B C m a b o:=by
      symm
      apply Finset.prod_biUnion
      intro A _ A' _ h
      exact ownerOccurrenceDisjoint B C m A A' h
    _=∏o:Occurrence B C m,occurrenceNumerator B C m a b o:=by rw [ownerOccurrenceCover]
    _=(∏f:F,a f)*(∏c:Correction B C m,b c.1):=by rw [Fintype.prod_sum_type];rfl
    _=_:=by rw [Fintype.prod_sigma];simp

theorem actualRestoredFactorialRegroup (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ):
    (∏A∈restoredOwnerRoster B C m,restoredFactorial B C m A)=
      ∏r:R,(omittedMultiplicity B C m r).factorial:=by
  classical
  unfold restoredFactorial
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl (fun r _=>actualCorrectionFactorialOnce B C m r)

end
end XuGap.ActualFlaggedCorrectionOwner851
#print axioms XuGap.ActualFlaggedCorrectionOwner851.ownerOccurrenceCover
#print axioms XuGap.ActualFlaggedCorrectionOwner851.ownerOccurrenceDisjoint
#print axioms XuGap.ActualFlaggedCorrectionOwner851.actualRestoredNumeratorRegroup
#print axioms XuGap.ActualFlaggedCorrectionOwner851.actualRestoredFactorialRegroup
