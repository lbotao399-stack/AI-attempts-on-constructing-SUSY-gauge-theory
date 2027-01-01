import ActualOldRestoredCorrectionOccurrenceQuotient432

/-! Direct original restored owner connectivity under physical
omitted correction compression. Literal original mixedPackingGraph944
has adjacency distinct vertices with intersecting support. Every
duplicate correction fiber is nonempty because it actually
hits a selected original flag; original flags remain distinct.
Source only. -/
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
local notation "s"=>occurrenceSupport B C m
local notation "t"=>actualOldRestoredCompressedSupport432 B C m C' p
local notation "π"=>actualOldRestoredCompressedOccurrence432 B C m p

/-- Actual original graph reach equivalent to overlap-reflexive
reach. Physical overlap of the same vertex is already reflexive,
not an extra incompatible edge. -/
theorem actualOldMixedPackingOverlapReach432 {V:Type}(S:V→Finset Site)(u v:V):
    (mixedPackingGraph944 S).Reachable u v↔actualOldPhysicalOverlapReach432 S u v:=by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil=>exact Relation.ReflTransGen.refl
    | cons he w ih=>
      have hstep:actualOldPhysicalOverlapStep432 S _ _:=by
        obtain ⟨x,hx⟩:=Finset.not_disjoint_iff_nonempty_inter.mp he.2
        exact ⟨x,Finset.mem_inter.mp hx⟩
      exact Relation.ReflTransGen.head hstep ih
  · intro h
    induction h with
    | refl=>exact ⟨SimpleGraph.Walk.nil⟩
    | @tail b c h hstep ih=>
      obtain ⟨x,hx,hy⟩:=hstep
      by_cases hEq:b=c
      · subst c;exact ih
      · exact ih.trans ⟨SimpleGraph.Walk.cons ⟨hEq,fun hd=>(Finset.disjoint_left.mp hd) hx hy⟩
          SimpleGraph.Walk.nil⟩

theorem actualOldRestoredCorrectionOwnerQuotientReach432(a b:Occ):
    (mixedPackingGraph944 s).Reachable a b↔
      (mixedPackingGraph944 t).Reachable (π a) (π b):=by
  rw [actualOldMixedPackingOverlapReach432,actualOldMixedPackingOverlapReach432]
  exact actualOldPhysicalOverlapQuotientReachIff432 π s t
    (actualOldRestoredCompressedSupportEq432 B C m C' p hC)
    (actualOldRestoredCompressedOccurrenceSurj432 B C m p)
    (actualOldRestoredCompressedDuplicateNonempty432 B C m C' p hC) a b

theorem actualOldRestoredCorrectionOwnerQuotientEq432(a b:Occ):
    restoredOwner B C m a=restoredOwner B C m b↔
      (mixedPackingGraph944 t).connectedComponentMk(π a)=
        (mixedPackingGraph944 t).connectedComponentMk(π b):=by
  unfold restoredOwner
  rw [SimpleGraph.ConnectedComponent.eq,SimpleGraph.ConnectedComponent.eq]
  exact actualOldRestoredCorrectionOwnerQuotientReach432 B C m C' p hC a b

end
end Step17Source.Occupied.Marked
