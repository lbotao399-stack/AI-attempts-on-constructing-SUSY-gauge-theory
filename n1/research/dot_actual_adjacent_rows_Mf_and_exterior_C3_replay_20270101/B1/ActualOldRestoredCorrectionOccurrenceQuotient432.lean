import OriginalActualFlaggedCorrectionOwner851
import ActualOldRatioPhysicalOverlapQuotient432

/-! Actual original second restoration support graph quotient:
fixed genuine selected flagged family and complete omitted regular
tuple label fibers compressed by true physical support. Every
positive correction occurrence meets an actual flag, so duplicate
compressed correction support is nonempty (not assumed globally).
No old correction multiplicity or factorial is dropped from the
numerical numerator. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFlaggedCorrectionOwner851
open scoped BigOperators
noncomputable section
variable {Site F R R':Type}[DecidableEq Site][Fintype F][Fintype R]
  [Fintype R'][DecidableEq R']
variable (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)
variable (C':R'→Finset Site)(p:R→R')
variable (hC:∀r,C r=C'(p r))
local notation "Occ"=>Occurrence B C m

/-- Finite compressed correction label is present iff at least
one genuine original omitted copy exists. No false absent
label; all repeated numeric positions are retained in Occ. -/
def actualOldRestoredCompressedCorrectionRoster432:Finset R':=
  (Finset.univ.filter fun r:R=>0<omittedMultiplicity B C m r).image p

local notation "Q"=>actualOldRestoredCompressedCorrectionRoster432 B C m p
local notation "Comp"=>F⊕↥Q

def actualOldRestoredCompressedOccurrence432(o:Occ):Comp:=
  match o with
  | .inl f=>.inl f
  | .inr c=>.inr ⟨p c.1,Finset.mem_image.mpr
      ⟨c.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.zero_lt_of_lt c.2.isLt⟩,rfl⟩⟩

def actualOldRestoredCompressedSupport432:Comp→Finset Site:=Sum.elim B (fun q=>C' q.val)

theorem actualOldRestoredCompressedOccurrenceSurj432:
    Function.Surjective (actualOldRestoredCompressedOccurrence432 B C m p):=by
  rintro (f|q)
  · exact ⟨.inl f,rfl⟩
  · obtain ⟨r,hr,hp⟩:=Finset.mem_image.mp q.property
    have hn:0<omittedMultiplicity B C m r:=(Finset.mem_filter.mp hr).2
    refine ⟨.inr ⟨r,⟨0,hn⟩⟩,?_⟩
    exact congrArg Sum.inr (Subtype.ext hp)

theorem actualOldRestoredCompressedSupportEq432(o:Occ):
    occurrenceSupport B C m o=
      actualOldRestoredCompressedSupport432 B C m C' p
        (actualOldRestoredCompressedOccurrence432 B C m p o):=by
  rcases o with f|c
  · rfl
  · exact hC c.1

theorem actualOldRestoredCompressedDuplicateNonempty432(o o':Occ)
    (he:actualOldRestoredCompressedOccurrence432 B C m p o=
      actualOldRestoredCompressedOccurrence432 B C m p o')(hne:o≠o'):
    (actualOldRestoredCompressedSupport432 B C m C' p
      (actualOldRestoredCompressedOccurrence432 B C m p o)).Nonempty:=by
  rcases o with f|c
  · rcases o' with f'|c'
    · have hh:f=f':=Sum.inl.inj he
      exact (hne (congrArg Sum.inl hh)).elim
    · cases he
  · have hc: (C c.1).Nonempty:=by
      obtain ⟨f,hf⟩:=actualCorrectionMeets B C m c
      exact (Finset.not_disjoint_iff_nonempty_inter.mp hf).mono Finset.inter_subset_right
    rw [←actualOldRestoredCompressedSupportEq432 B C m C' p hC (.inr c)]
    exact hc

end
end Step17Source.Occupied.Marked
