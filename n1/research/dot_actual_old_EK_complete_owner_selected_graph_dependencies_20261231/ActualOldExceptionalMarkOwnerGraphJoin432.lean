import ActualOldStartupOwnerExactIdentification432
import ActualOldGlobalComponentOneMarginal432

/-! Actual exceptional collar source mark and existing K owner
share the same physical projected support. Witness is the
true stored plaquette anchor and its actual physical first
positive edge, not a chosen numerical nonzero output. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualRepairReferenceCell851 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualFlaggedCorrectionOwner851
open Step17Source.Occupied.HardTwo
noncomputable section
variable {n m k:ℕ}[NeZero n][NeZero m]
variable (D:ActualOldStartupFlagGeometry432 (n:=n))

def actualOldStartupOwnerFineSupport432(A:D.Owner432):Finset (Site n):=
  (Finset.univ.filter (fun o:OldRestoredOccurrence432 D=>
    restoredOwner D.halo actualOldPlaquetteCorners432 D.mult o=A)).biUnion
      (occurrenceSupport D.halo actualOldPlaquetteCorners432 D.mult)

theorem actualOldStartupOwnerContainsMarkedPlaquette432
    (p:OldPlaquetteIndex n)(hp:actualOldStartupTouched432 D.flags p):
    actualOldPlaquetteCorners432 p⊆actualOldStartupOwnerFineSupport432 D (D.owner432 p hp):=by
  intro y hy
  apply Finset.mem_biUnion.mpr
  exact ⟨.inr (D.occurrence432 p hp),Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,hy⟩

def actualOldStartupOwnerParentSupport432(L:ℕ)(A:D.Owner432):Finset (NativeSite m):=
  (actualOldStartupOwnerFineSupport432 D A).image (nativeCenteredParent (m:=m) L)

theorem actualOldStartupOwnerParentAnchor432(L:ℕ)
    (p:OldPlaquetteIndex n)(hp:actualOldStartupTouched432 D.flags p):
    nativeCenteredParent (m:=m) L p.1∈actualOldStartupOwnerParentSupport432 (m:=m) D L (D.owner432 p hp):=
  Finset.mem_image.mpr ⟨p.1,actualOldStartupOwnerContainsMarkedPlaquette432 D p hp
    (by simp [actualOldPlaquetteCorners432]),rfl⟩

/-- Actual exceptional selected K raw read record, retaining
the complete original structural owner and all other recorded
support. The caller's actual old K reads still include its
full numerical rotation/repair/negative test roster. -/
def actualOldStartupOwnerSupportRecord432(L:ℕ)(A:D.Owner432)
    (reads:List (ActualOldPhysicalRead432 n m))
    (guardRaw:Finset (Link n))(guardCoarse:Finset (Link m))
    (extra:Finset (NativeSite m)):ActualOldPhysicalSupportRecord432 (n:=n)(m:=m):=
  ⟨reads,guardRaw,guardCoarse,actualOldStartupOwnerParentSupport432 D L A∪extra⟩

variable {FineCell CoarseCell:Type}(L:ℕ)(F:ActualAuxiliaryForestPaths n)
variable (CF:CellComplex (n:=n)(Cell:=FineCell))(CC:CellComplex (n:=m)(Cell:=CoarseCell))

/-- Marked p's true first stored edge contributes actual parent
of p anchor to the complete raw read closure. -/
theorem actualOldRawPlaquetteAnchorSupport432
    (r:ActualOldPhysicalSupportRecord432 (n:=n)(m:=m))(p:OldPlaquetteIndex n)
    (hr:ActualOldPhysicalRead432.raw (p.1,p.2.1)∈r.reads):
    nativeCenteredParent (m:=m) L p.1∈r.support L F CF CC:=by
  let e:Link n:=(p.1,p.2.1)
  have he:e∈ActualOldPhysicalRead432.rawSet r.reads:=by
    unfold ActualOldPhysicalRead432.rawSet
    apply List.mem_toFinset.mpr
    exact List.mem_filterMap.mpr ⟨.raw e,hr,rfl⟩
  have hfull:e∈ActualOldPhysicalRead432.fullRawSet r.reads F CF r.guardRaw:=by
    unfold ActualOldPhysicalRead432.fullRawSet actualOldCompleteRawReadUnion432
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ he))
  apply (actualOldCompleteRawEndpointParent432 L F CF CC r.reads r.guardRaw r.guardCoarse
    r.structural e hfull)
  simp [actualOldFineLinkParentSites432,e]

theorem actualOldKOwnerAnchorSupport432
    (p:OldPlaquetteIndex n)(hp:actualOldStartupTouched432 D.flags p)
    (reads:List (ActualOldPhysicalRead432 n m))
    (guardRaw:Finset (Link n))(guardCoarse:Finset (Link m))
    (extra:Finset (NativeSite m)):
    nativeCenteredParent (m:=m) L p.1∈
      (actualOldStartupOwnerSupportRecord432 D L (D.owner432 p hp) reads guardRaw guardCoarse extra).support
        L F CF CC:=by
  have h:=actualOldStartupOwnerParentAnchor432 (m:=m) D L p hp
  unfold ActualOldPhysicalSupportRecord432.support actualOldCompleteProjectedSupport432
    actualOldStartupOwnerSupportRecord432
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))))

/-- The true exact support witness through actual physical p.
Both corresponding original occurrence records join in the
same original support graph; selected exceptional K membership
follows from actualOldSelectedExceptionalOwner432. -/
theorem actualOldExceptionalMarkOwnerOverlap432
    (p:OldPlaquetteIndex n)(hp:actualOldStartupTouched432 D.flags p)
    (source:ActualOldPhysicalSupportRecord432 (n:=n)(m:=m))
    (hsource:ActualOldPhysicalRead432.raw (p.1,p.2.1)∈source.reads)
    (reads:List (ActualOldPhysicalRead432 n m))
    (guardRaw:Finset (Link n))(guardCoarse:Finset (Link m))
    (extra:Finset (NativeSite m)):
    ∃y:NativeSite m,y∈source.support L F CF CC∧
      y∈(actualOldStartupOwnerSupportRecord432 D L (D.owner432 p hp)
        reads guardRaw guardCoarse extra).support L F CF CC:=
  ⟨nativeCenteredParent L p.1,actualOldRawPlaquetteAnchorSupport432 L F CF CC source p hsource,
    actualOldKOwnerAnchorSupport432 D L F CF CC p hp reads guardRaw guardCoarse extra⟩

end
end Step17Source.Occupied.Marked
