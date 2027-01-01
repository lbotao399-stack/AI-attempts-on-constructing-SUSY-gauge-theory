import ActualOldRestoredCorrectionOwnerQuotient432

/-! Actual original restored owner physical union and own flags
after proof-only omitted correction label compression. Same
fixed genuine selected flag occurrences F, every compressed
positive correction fiber is actual nonempty support. No
change to original numeric multiplicities/factorial. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFlaggedCorrectionOwner851
noncomputable section
variable {Site F R R':Type}[DecidableEq Site][Fintype F][Fintype R]
  [Fintype R'][DecidableEq R']
variable (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)
variable (C':R'→Finset Site)(p:R→R')
variable (hC:∀r,C r=C'(p r))
local notation "Occ"=>Occurrence B C m
local notation "Q"=>actualOldRestoredCompressedCorrectionRoster432 B C m p
local notation "Comp"=>F⊕↥Q
local notation "t"=>actualOldRestoredCompressedSupport432 B C m C' p
local notation "π"=>actualOldRestoredCompressedOccurrence432 B C m p
local notation "owner" a=>(mixedPackingGraph944 t).connectedComponentMk a

theorem actualOldRestoredCorrectionSupportQuotient432(a:Occ):
    restoredSupport B C m (restoredOwner B C m a)=
      {x:Site|∃b:Comp,owner b=owner (π a)∧x∈t b}:=by
  ext x
  constructor
  · rintro ⟨b,hb,hx⟩
    exact ⟨π b,(actualOldRestoredCorrectionOwnerQuotientEq432 B C m C' p hC b a).mp hb,
      (actualOldRestoredCompressedSupportEq432 B C m C' p hC b) ▸ hx⟩
  · rintro ⟨b,hb,hx⟩
    obtain ⟨q,hq⟩:=actualOldRestoredCompressedOccurrenceSurj432 B C m p b
    refine ⟨q,(actualOldRestoredCorrectionOwnerQuotientEq432 B C m C' p hC q a).mpr ?_,?_⟩
    · simpa [hq] using hb
    · rw [actualOldRestoredCompressedSupportEq432 B C m C' p hC q,hq]
      exact hx

theorem actualOldRestoredCorrectionAssignedFlagsQuotient432 (J:F→Finset Site)(a:Occ):
    assignedRestoredFlags B C m J (restoredOwner B C m a)=
      {x:Site|∃f:F,owner (.inl f)=owner (π a)∧x∈J f}:=by
  ext x
  constructor
  · rintro ⟨f,hf,hx⟩
    exact ⟨f,(actualOldRestoredCorrectionOwnerQuotientEq432 B C m C' p hC (.inl f) a).mp hf,hx⟩
  · rintro ⟨f,hf,hx⟩
    exact ⟨f,(actualOldRestoredCorrectionOwnerQuotientEq432 B C m C' p hC (.inl f) a).mpr hf,hx⟩

end
end Step17Source.Occupied.Marked
