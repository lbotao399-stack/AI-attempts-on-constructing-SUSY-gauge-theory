import XuGap.OriginalMixedPackingComponents944
import Mathlib.Tactic

/-! Original §12.2 actual omitted regular cluster list. A
correction occurrence exists only if its complete support meets
the genuine original flagged family. All repeated copies of
one actual cluster belong to the same restored owner. The
output flag predicate on the merged support is derived from
the original exact flag coverage, not reimposed as a new test
in the support-overlap graph. -/
namespace XuGap.ActualFlaggedCorrectionOwner851
open scoped BigOperators
noncomputable section
variable {Site F R:Type}[Fintype F][DecidableEq Site]

def omittedMultiplicity (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)(r:R):ℕ:=by
  classical exact if ∃ f,¬Disjoint (B f) (C r) then m r else 0

abbrev Correction (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ):Type:=
  Σ r:R,Fin (omittedMultiplicity B C m r)

abbrev Occurrence (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ):Type:=F⊕Correction B C m

def occurrenceSupport (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)
    (o:Occurrence B C m):Finset Site:=Sum.elim B (fun c=>C c.1) o

abbrev RestoredOwner (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ):Type:=
  (mixedPackingGraph944 (occurrenceSupport B C m)).ConnectedComponent

def restoredOwner (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)
    (o:Occurrence B C m):RestoredOwner B C m:=
  (mixedPackingGraph944 (occurrenceSupport B C m)).connectedComponentMk o

theorem actualCorrectionMeets (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)
    (c:Correction B C m):∃ f,¬Disjoint (B f) (C c.1):=by
  classical
  by_contra h
  have hh:c.2.val<omittedMultiplicity B C m c.1:=c.2.isLt
  simp [omittedMultiplicity,h] at hh

theorem restoredOwnerOverlap (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)
    (a b:Occurrence B C m)(h:¬Disjoint (occurrenceSupport B C m a) (occurrenceSupport B C m b)):
    restoredOwner B C m a=restoredOwner B C m b:=by
  classical
  by_cases he:a=b
  · rw [he]
  · exact SimpleGraph.ConnectedComponent.sound (show (mixedPackingGraph944
      (occurrenceSupport B C m)).Adj a b from ⟨he,h⟩).reachable

theorem actualCorrectionHasTrueFlagOwner (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)
    (c:Correction B C m):∃f,restoredOwner B C m (.inr c)=restoredOwner B C m (.inl f):=by
  obtain ⟨f,h⟩:=actualCorrectionMeets B C m c
  exact ⟨f,restoredOwnerOverlap B C m _ _ (fun hd=>h hd.symm)⟩

theorem actualRestoredOwnerHasFlag (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)
    (A:RestoredOwner B C m):∃f,restoredOwner B C m (.inl f)=A:=by
  induction A using SimpleGraph.ConnectedComponent.ind with
  | h o=>
    cases o with
    | inl f=>exact ⟨f,rfl⟩
    | inr c=>
      obtain ⟨f,h⟩:=actualCorrectionHasTrueFlagOwner B C m c
      exact ⟨f,h.symm⟩

theorem actualRepeatedCorrectionOneOwner (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)
    (a b:Correction B C m)(h:a.1=b.1):
    restoredOwner B C m (.inr a)=restoredOwner B C m (.inr b):=by
  obtain ⟨f,hf⟩:=actualCorrectionMeets B C m a
  have hC:(C a.1).Nonempty:=Finset.not_disjoint_iff_nonempty_inter.mp hf |>.mono (Finset.inter_subset_right)
  apply restoredOwnerOverlap B C m
  change ¬Disjoint (C a.1) (C b.1)
  rw [←h]
  simpa using hC.ne_empty

def restoredSupport (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)
    (A:RestoredOwner B C m):Set Site:=
  mixedPackingBlock944 (occurrenceSupport B C m) (restoredOwner B C m) A

theorem actualRestoredSupportsDisjoint (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)
    {A A':RestoredOwner B C m}(h:A≠A'):
    Disjoint (restoredSupport B C m A) (restoredSupport B C m A'):=by
  unfold restoredSupport
  apply mixedActualComponentsDisjoint944
  · intro a b
    exact SimpleGraph.ConnectedComponent.eq
  · exact h

def assignedRestoredFlags (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)
    (J:F→Finset Site)(A:RestoredOwner B C m):Set Site:=
  {s|∃f,restoredOwner B C m (.inl f)=A∧s∈J f}

theorem actualFinalFlagPredicate (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)
    (J:F→Finset Site)(flags:Finset Site)(A:RestoredOwner B C m)
    (hsub:∀f,J f⊆B f)(hcover:∀s,s∈flags↔∃f,s∈J f):
    (↑flags:Set Site)∩restoredSupport B C m A=assignedRestoredFlags B C m J A:=by
  ext s
  constructor
  · rintro ⟨hs,hsupp⟩
    obtain ⟨f,hf⟩:=(hcover s).mp hs
    obtain ⟨o,ho,hso⟩:=hsupp
    have hb:s∈occurrenceSupport B C m (.inl f):=hsub f hf
    have hjoin:restoredOwner B C m (.inl f)=restoredOwner B C m o:=
      restoredOwnerOverlap B C m _ _ (fun hd=>(Finset.disjoint_left.mp hd) hb hso)
    exact ⟨f,hjoin.trans ho,hf⟩
  · rintro ⟨f,hf,hj⟩
    exact ⟨(hcover s).mpr ⟨f,hj⟩,⟨.inl f,hf,hsub f hj⟩⟩

end
end XuGap.ActualFlaggedCorrectionOwner851
#print axioms XuGap.ActualFlaggedCorrectionOwner851.actualCorrectionMeets
#print axioms XuGap.ActualFlaggedCorrectionOwner851.actualRestoredOwnerHasFlag
#print axioms XuGap.ActualFlaggedCorrectionOwner851.actualRepeatedCorrectionOneOwner
#print axioms XuGap.ActualFlaggedCorrectionOwner851.actualRestoredSupportsDisjoint
#print axioms XuGap.ActualFlaggedCorrectionOwner851.actualFinalFlagPredicate
