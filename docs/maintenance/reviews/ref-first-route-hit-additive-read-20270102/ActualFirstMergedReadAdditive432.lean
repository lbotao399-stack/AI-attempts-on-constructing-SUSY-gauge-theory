import ActualFirstDirectAssignmentSource432
import Step05ActualFirstAugmentedGasOwnWindowRead432
import Mathlib.Tactic

/-! Exact union additivity of original complete three-grid
read closure, active Used and own windows. This is physical
support only, not a numerical factorization or covariance claim. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualOrdinaryProjectedComponentWindow851 XuGap.NativeSchwartz
variable {N M:ℕ+}{I:Type}[Fintype I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
variable (D:ActualFirstCompatibleReadExpansion432 N M)
variable {FineCell CoarseCell:Type}(F:ActualAuxiliaryForestPaths N.val)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (w:Windows I (Link (N*2).val×Fin 3))
local notation "Rec"=>ActualFirstCompleteSupportRecord432 N M (I:=I)
variable (a b:Rec)

/-- Actual raw expansion of concatenated read list and union
of each guard, including both hard halves and true repaired closures. -/
theorem actualFirstMergedRawRead432:
    (mergeFirstActualSupport432 a b).raw D cutF cutN F CF=
      a.raw D cutF cutN F CF∪b.raw D cutF cutN F CF:=by
  classical
  ext z
  simp [mergeFirstActualSupport432,ActualFirstCompleteSupportRecord432.raw,
    actualFirstCompleteRawRead432,actualFirstCompleteMIDRaw432,
    actualFirstExpandedRaw432,actualFirstExpandedMIDRaw432,actualFirstExpandedColumn432,
    actualFirstExpandedIncoming432,ActualFirstPhysicalRead432.rawSet,ActualFirstPhysicalRead432.midRawSet,
    ActualFirstPhysicalRead432.columnSet,ActualFirstPhysicalRead432.incomingSet,
    ActualFirstPhysicalRead432.compatibleSet,List.filterMap_append,List.toFinset_append,Finset.biUnion_union,
    or_assoc,or_left_comm,or_comm]

/-- Original independent output repair and column coarse reads
remain the union of their actual constituent source reads. -/
theorem actualFirstMergedCoarseRead432:
    (mergeFirstActualSupport432 a b).coarse D CC L=
      a.coarse D CC L∪b.coarse D CC L:=by
  classical
  ext z
  simp [mergeFirstActualSupport432,ActualFirstCompleteSupportRecord432.coarse,
    actualFirstCompleteCoarseRead432,actualFirstExpandedCoarse432,actualFirstExpandedColumn432,
    ActualFirstPhysicalRead432.coarseSet,ActualFirstPhysicalRead432.columnSet,
    ActualFirstPhysicalRead432.compatibleSet,List.filterMap_append,List.toFinset_append,Finset.biUnion_union,
    or_assoc,or_left_comm,or_comm]

/-- Both endpoints, all structural sites and explicit coordinates
are additive under original physical record merge. No deletion
of negative or zero coefficient read. -/
theorem actualFirstMergedProjectedSupport432:
    (mergeFirstActualSupport432 a b).support D L cutF cutN F CF CC w=
      a.support D L cutF cutN F CF CC w∪b.support D L cutF cutN F CF CC w:=by
  classical
  unfold ActualFirstCompleteSupportRecord432.support
  rw [actualFirstMergedRawRead432 cutF cutN D F CF a b,
      actualFirstMergedCoarseRead432 L D CC a b]
  ext z
  simp [mergeFirstActualSupport432,ActualFirstPhysicalRead432.rawSiteSet,
    ActualFirstPhysicalRead432.midSiteSet,ActualFirstPhysicalRead432.coarseSiteSet,
    List.filterMap_append,List.toFinset_append,Finset.biUnion_union,
    Finset.image_union,or_assoc,or_left_comm,or_comm]

/-- Exact actual Used, including explicit local Z, preserves the
same constituent union. Does NOT assert independence from
support disjointness alone. -/
theorem actualFirstMergedUsedRead432:
    actualOldComponentCoordinates432 w ((mergeFirstActualSupport432 a b).raw D cutF cutN F CF)
      (mergeFirstActualSupport432 a b).explicitZ=
      actualOldComponentCoordinates432 w (a.raw D cutF cutN F CF) a.explicitZ∪
      actualOldComponentCoordinates432 w (b.raw D cutF cutN F CF) b.explicitZ:=by
  classical
  rw [actualFirstMergedRawRead432 cutF cutN D F CF a b]
  ext i
  simp only [actualOldComponentCoordinates432,mergeFirstActualSupport432,Finset.mem_union,
    actualOldUsedCoordinates_mem432]
  tauto

/-- Literal original full own window physical endpoint read on
the same actual union of Used. Still not a covariance theorem. -/
def actualFirstRecordWindowSites432 (S:Rec):Finset (FSite N):=
  (actualOldComponentCoordinates432 w (S.raw D cutF cutN F CF) S.explicitZ).biUnion
    (fun i=>(w.patch i).biUnion (fun q=>actualFirstRawEndpointPhysical432 N cutF q.1))

theorem actualFirstMergedWindowRead432:
    actualFirstRecordWindowSites432 cutF cutN D F CF w (mergeFirstActualSupport432 a b)=
      actualFirstRecordWindowSites432 cutF cutN D F CF w a∪actualFirstRecordWindowSites432 cutF cutN D F CF w b:=by
  unfold actualFirstRecordWindowSites432
  rw [actualFirstMergedUsedRead432 cutF cutN D F CF w a b,Finset.biUnion_union]

end Step17Source.Occupied.Marked.OlderReferenceFirst
