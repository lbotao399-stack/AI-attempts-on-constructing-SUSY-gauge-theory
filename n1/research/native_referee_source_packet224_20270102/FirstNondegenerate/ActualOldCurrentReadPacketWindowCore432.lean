import ActualOldOrdinaryPerOwnerDecoratedGraphReadsCore432
import ActualOldPhysicalReadClosureCore432
import ActualOldComponentUsedCoordinateUnion432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
  XuGap.ActualRepairReferenceCell851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{I:Type}[Fintype I][DecidableEq I]
structure ActualOldCurrentReadPacket432 (n m:ℕ)(Act:Type) where
  raw:Finset (Link n):=∅
  held:Finset (Link m):=∅
  columns:Finset (Link n×Fin 3):=∅
  z:Finset Act:=∅
  siteTags:Finset (Site m):=∅
  bondTags:Finset (Link m):=∅

def actualOldCurrentReadPacketUnion432 {n m:ℕ}{Q:Type}[DecidableEq Q]
    (a b:ActualOldCurrentReadPacket432 n m Q):ActualOldCurrentReadPacket432 n m Q where
  raw:=a.raw∪b.raw
  held:=a.held∪b.held
  columns:=a.columns∪b.columns
  z:=a.z∪b.z
  siteTags:=a.siteTags∪b.siteTags
  bondTags:=a.bondTags∪b.bondTags

theorem actualOldCurrentReadPacketUnionBondTags432 {n m:ℕ}{Q:Type}[DecidableEq Q]
    (a b:ActualOldCurrentReadPacket432 n m Q):
    a.bondTags⊆(actualOldCurrentReadPacketUnion432 a b).bondTags ∧
      b.bondTags⊆(actualOldCurrentReadPacketUnion432 a b).bondTags :=
  ⟨Finset.subset_union_left,Finset.subset_union_right⟩

variable (w:Windows I (Link n×Fin 3))
def actualOldCurrentReadPacketDecorate432
    (P:ActualOldCurrentReadPacket432 n m I)(D:ActualOrdinaryDecoratedRead n m):ActualOrdinaryDecoratedRead n m:=
  { D with
      base := D.base∪actualOldPhysicalLinkEndpoints432 P.raw
      windowReads := D.windowReads∪P.columns.image (fun c=>c.1.1)∪
        ((actualOldComponentCoordinates432 w P.raw P.z).biUnion w.patch).image (fun c=>c.1.1)
      outputSupport := D.outputSupport∪
        ((actualOldPhysicalLinkEndpoints432 P.held∪P.siteTags∪actualOldPhysicalLinkEndpoints432 P.bondTags).image toNativeSite) }

theorem actualOldCurrentReadPacketWindowMem432(P:ActualOldCurrentReadPacket432 n m I)(D:ActualOrdinaryDecoratedRead n m)
    (i:I)(hi:i∈actualOldComponentCoordinates432 w P.raw P.z)(q:Link n×Fin 3)(hq:q∈w.patch i):
    q.1.1∈(actualOldCurrentReadPacketDecorate432 w P D).windowReads:=by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q,Finset.mem_biUnion.mpr ⟨i,hi,hq⟩,rfl⟩)

theorem actualOldCurrentReadPacketUsedAnchor432(L:ℕ)(P:ActualOldCurrentReadPacket432 n m I)(D:ActualOrdinaryDecoratedRead n m)
    (i:I)(hi:i∈actualOldComponentCoordinates432 w P.raw P.z)(q:Link n×Fin 3)(hq:q∈w.patch i):
    nativeCenteredParent (m:=m) L q.1.1∈ordinaryOutputCompleteSupport L (actualOldCurrentReadPacketDecorate432 w P D):=by
  have hw:=actualOldCurrentReadPacketWindowMem432 w P D i hi q hq
  have hf:q.1.1∈ordinaryFineCompleteSupport (actualOldCurrentReadPacketDecorate432 w P D):=by
    unfold ordinaryFineCompleteSupport
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hw)
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q.1.1,hf,rfl⟩)

variable {FineCell CoarseCell:Type}
def actualOldNativeCurrentPacketComplete432(L:ℕ)(F:ActualAuxiliaryForestPaths n)
    (CF:CellComplex (n:=n) (Cell:=FineCell))(CC:CellComplex (n:=m) (Cell:=CoarseCell))
    (tokens:List (ActualOldPhysicalRead432 n m))(P:ActualOldCurrentReadPacket432 n m I):ActualOldCurrentReadPacket432 n m I:=
  { P with
      raw := ActualOldPhysicalRead432.fullRawSet tokens F CF P.raw
      held := ActualOldPhysicalRead432.fullCoarseSet tokens L CC P.held }

def actualOldNativeCurrentPacketCompleteDecorate432(L:ℕ)(F:ActualAuxiliaryForestPaths n)
    (CF:CellComplex (n:=n) (Cell:=FineCell))(CC:CellComplex (n:=m) (Cell:=CoarseCell))
    (tokens:List (ActualOldPhysicalRead432 n m))(P:ActualOldCurrentReadPacket432 n m I)(D:ActualOrdinaryDecoratedRead n m):ActualOrdinaryDecoratedRead n m:=
  let Q:=actualOldNativeCurrentPacketComplete432 L F CF CC tokens P
  actualOldOrdinaryDecorateOwnerRead432 (actualOldCurrentReadPacketDecorate432 w Q D) tokens Q.raw Q.held

theorem actualOldNativeCurrentPacketCompleteUsedAnchor432(L:ℕ)(F:ActualAuxiliaryForestPaths n)
    (CF:CellComplex (n:=n) (Cell:=FineCell))(CC:CellComplex (n:=m) (Cell:=CoarseCell))
    (tokens:List (ActualOldPhysicalRead432 n m))(P:ActualOldCurrentReadPacket432 n m I)(D:ActualOrdinaryDecoratedRead n m)
    (i:I)(hi:i∈actualOldComponentCoordinates432 w (ActualOldPhysicalRead432.fullRawSet tokens F CF P.raw) P.z)
    (q:Link n×Fin 3)(hq:q∈w.patch i):
    nativeCenteredParent (m:=m) L q.1.1∈ordinaryOutputCompleteSupport L (actualOldNativeCurrentPacketCompleteDecorate432 w L F CF CC tokens P D):=by
  let Q:=actualOldNativeCurrentPacketComplete432 L F CF CC tokens P
  have hw:=actualOldCurrentReadPacketWindowMem432 w Q D i hi q hq
  have hw':q.1.1∈(actualOldNativeCurrentPacketCompleteDecorate432 w L F CF CC tokens P D).windowReads:=hw
  have hf:q.1.1∈ordinaryFineCompleteSupport (actualOldNativeCurrentPacketCompleteDecorate432 w L F CF CC tokens P D):=by
    unfold ordinaryFineCompleteSupport
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hw')
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q.1.1,hf,rfl⟩)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldCurrentReadPacketUnionBondTags432
#print axioms Step17Source.Occupied.Marked.actualOldCurrentReadPacketWindowMem432
#print axioms Step17Source.Occupied.Marked.actualOldCurrentReadPacketUsedAnchor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCurrentPacketCompleteUsedAnchor432
