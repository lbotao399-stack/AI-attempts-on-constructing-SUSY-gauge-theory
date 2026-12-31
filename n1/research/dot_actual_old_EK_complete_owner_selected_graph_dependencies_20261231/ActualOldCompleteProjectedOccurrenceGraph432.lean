import ActualOldCompleteMarkedSelectedAssignment432
import OriginalActualGeneratedSeedGeometry851
import XuGap.OriginalMixedPackingComponents944

/-! Actual OLD physical complete read closure projected to the
true common coarse lattice, BEFORE support overlap. Raw and
coarse links contribute both physical endpoints. Slot sites
are support only, not numerical Gaussian coordinates. Read
closure retains actual raw-tree/coarse replica and independent
repair owner paths; extra structural support is the original
actual complete hull, not inferred from a collapsed coefficient. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
open XuGap.ActualGeneratedSeedGeometry851 XuGap
open Step17Source.Occupied.HardTwo
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

def actualOldFineLinkParentSites432(L:ℕ)(e:Link n):Finset (NativeSite m):=
  {nativeCenteredParent L e.1,nativeCenteredParent L (advance e.1 e.2)}

def actualOldCoarseLinkSites432(e:Link m):Finset (NativeSite m):=
  {toNativeSite e.1,toNativeSite (advance e.1 e.2)}

def actualOldCompleteProjectedSupport432 {FineCell CoarseCell:Type}
    (L:ℕ)(F:ActualAuxiliaryForestPaths n)
    (CF:CellComplex (n:=n)(Cell:=FineCell))(CC:CellComplex (n:=m)(Cell:=CoarseCell))
    (r:List (ActualOldPhysicalRead432 n m))
    (guardRaw:Finset (Link n))(guardCoarse:Finset (Link m))
    (structural:Finset (NativeSite m)):Finset (NativeSite m):=
  structural ∪
    ((ActualOldPhysicalRead432.fullRawSet r F CF guardRaw).biUnion
      (actualOldFineLinkParentSites432 (m:=m) L)) ∪
    ((ActualOldPhysicalRead432.fullCoarseSet r L CC guardCoarse).biUnion actualOldCoarseLinkSites432) ∪
    ((ActualOldPhysicalRead432.fineSiteSet r).image (nativeCenteredParent (m:=m) L)) ∪
    ((ActualOldPhysicalRead432.coarseSiteSet r).image toNativeSite)

theorem actualOldCompleteRawEndpointParent432 {FineCell CoarseCell:Type}
    (L:ℕ)(F:ActualAuxiliaryForestPaths n)
    (CF:CellComplex (n:=n)(Cell:=FineCell))(CC:CellComplex (n:=m)(Cell:=CoarseCell))
    (r:List (ActualOldPhysicalRead432 n m))
    (guardRaw:Finset (Link n))(guardCoarse:Finset (Link m))
    (structural:Finset (NativeSite m))(e:Link n)
    (he:e∈ActualOldPhysicalRead432.fullRawSet r F CF guardRaw):
    actualOldFineLinkParentSites432 (m:=m) L e⊆
      actualOldCompleteProjectedSupport432 L F CF CC r guardRaw guardCoarse structural:=by
  intro y hy
  unfold actualOldCompleteProjectedSupport432
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,he,hy⟩))))

theorem actualOldCompleteCoarseEndpoint432 {FineCell CoarseCell:Type}
    (L:ℕ)(F:ActualAuxiliaryForestPaths n)
    (CF:CellComplex (n:=n)(Cell:=FineCell))(CC:CellComplex (n:=m)(Cell:=CoarseCell))
    (r:List (ActualOldPhysicalRead432 n m))
    (guardRaw:Finset (Link n))(guardCoarse:Finset (Link m))
    (structural:Finset (NativeSite m))(e:Link m)
    (he:e∈ActualOldPhysicalRead432.fullCoarseSet r L CC guardCoarse):
    actualOldCoarseLinkSites432 e⊆
      actualOldCompleteProjectedSupport432 L F CF CC r guardRaw guardCoarse structural:=by
  intro y hy
  unfold actualOldCompleteProjectedSupport432
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,he,hy⟩)))

/-- A genuinely selected complete original occurrence, with
all already registered read and structural guard labels.
Separate actual raw hold and explicit Z data remain for the
one selected marginal; the support projection is just geometry. -/
structure ActualOldPhysicalSupportRecord432 where
  reads:List (ActualOldPhysicalRead432 n m)
  guardRaw:Finset (Link n)
  guardCoarse:Finset (Link m)
  structural:Finset (NativeSite m)

def ActualOldPhysicalSupportRecord432.support {FineCell CoarseCell:Type}
    (L:ℕ)(F:ActualAuxiliaryForestPaths n)
    (CF:CellComplex (n:=n)(Cell:=FineCell))(CC:CellComplex (n:=m)(Cell:=CoarseCell))
    (r:ActualOldPhysicalSupportRecord432 (n:=n)(m:=m)):Finset (NativeSite m):=
  actualOldCompleteProjectedSupport432 L F CF CC r.reads r.guardRaw r.guardCoarse r.structural

/-- Original complete support overlap on the already selected
true physical occurrence type; no numerical threshold or
independent component partition. -/
abbrev ActualOldPhysicalOccurrenceGraph432 {K FineCell CoarseCell:Type}
    (L:ℕ)(F:ActualAuxiliaryForestPaths n)
    (CF:CellComplex (n:=n)(Cell:=FineCell))(CC:CellComplex (n:=m)(Cell:=CoarseCell))
    (r:K→ActualOldPhysicalSupportRecord432 (n:=n)(m:=m)):=
  mixedPackingGraph944 (fun i=>(r i).support L F CF CC)

def actualOldPhysicalOccurrenceComponent432 {K FineCell CoarseCell:Type}
    (L:ℕ)(F:ActualAuxiliaryForestPaths n)
    (CF:CellComplex (n:=n)(Cell:=FineCell))(CC:CellComplex (n:=m)(Cell:=CoarseCell))
    (r:K→ActualOldPhysicalSupportRecord432 (n:=n)(m:=m))(i:K):
    (ActualOldPhysicalOccurrenceGraph432 L F CF CC r).ConnectedComponent:=
  (ActualOldPhysicalOccurrenceGraph432 L F CF CC r).connectedComponentMk i

theorem actualOldPhysicalOccurrenceOverlap432 {K FineCell CoarseCell:Type}
    (L:ℕ)(F:ActualAuxiliaryForestPaths n)
    (CF:CellComplex (n:=n)(Cell:=FineCell))(CC:CellComplex (n:=m)(Cell:=CoarseCell))
    (r:K→ActualOldPhysicalSupportRecord432 (n:=n)(m:=m))(i j:K)
    (y:NativeSite m)(hi:y∈(r i).support L F CF CC)(hj:y∈(r j).support L F CF CC):
    actualOldPhysicalOccurrenceComponent432 L F CF CC r i=
      actualOldPhysicalOccurrenceComponent432 L F CF CC r j:=by
  by_cases he:i=j
  · rw [he]
  · exact SimpleGraph.ConnectedComponent.eq.mpr
      (show (ActualOldPhysicalOccurrenceGraph432 L F CF CC r).Adj i j from
        ⟨he,fun hd=>(Finset.disjoint_left.mp hd) hi hj⟩).reachable

end
end Step17Source.Occupied.Marked
