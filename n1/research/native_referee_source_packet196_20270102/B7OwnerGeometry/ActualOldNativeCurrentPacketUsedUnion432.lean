import ActualOldCurrentReadPacketWindowCore432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
  XuGap.ActualRepairReferenceCell851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{I Key:Type}[Fintype I][DecidableEq I][DecidableEq Key]
variable (w:Windows I (Link n×Fin 3))(Gamma:Finset Key)(P:Key→ActualOldCurrentReadPacket432 n m I)
def actualOldNativeCurrentPacketUsedUnion432:Finset I:=
  actualOldComponentCoordinates432 w (Gamma.biUnion fun k=>(P k).raw) (Gamma.biUnion fun k=>(P k).z)

theorem actualOldNativeCurrentPacketUsedUnionEq432:
    actualOldNativeCurrentPacketUsedUnion432 w Gamma P=
      Gamma.biUnion fun k=>actualOldComponentCoordinates432 w (P k).raw (P k).z:=by
  classical
  ext i
  constructor
  · intro hi
    have h:= (actualOldComponentCoordinates_mem432 w (Gamma.biUnion fun k=>(P k).raw) (Gamma.biUnion fun k=>(P k).z) i).mp hi
    rcases h with hr|hz
    · obtain ⟨k,hk,hr⟩:=Finset.mem_biUnion.mp hr
      exact Finset.mem_biUnion.mpr ⟨k,hk,actualOldComponent_raw_mem432 w (P k).raw (P k).z i hr⟩
    · obtain ⟨k,hk,hz⟩:=Finset.mem_biUnion.mp hz
      exact Finset.mem_biUnion.mpr ⟨k,hk,actualOldComponent_Z_mem432 w (P k).raw (P k).z i hz⟩
  · intro hi
    obtain ⟨k,hk,hi⟩:=Finset.mem_biUnion.mp hi
    rcases (actualOldComponentCoordinates_mem432 w (P k).raw (P k).z i).mp hi with hr|hz
    · exact actualOldComponent_raw_mem432 w _ _ i (Finset.mem_biUnion.mpr ⟨k,hk,hr⟩)
    · exact actualOldComponent_Z_mem432 w _ _ i (Finset.mem_biUnion.mpr ⟨k,hk,hz⟩)

variable {FineCell CoarseCell:Type}(L:ℕ)(F:ActualAuxiliaryForestPaths n)
variable (CF:CellComplex (n:=n) (Cell:=FineCell))(CC:CellComplex (n:=m) (Cell:=CoarseCell))
variable (tokens:Key→List (ActualOldPhysicalRead432 n m))(base:Key→ActualOrdinaryDecoratedRead n m)
local notation "Q"=>fun k:Key=>actualOldNativeCurrentPacketComplete432 L F CF CC (tokens k) (P k)
theorem actualOldNativeCurrentPacketUnionWindowSupport432(i:I)(hi:i∈actualOldNativeCurrentPacketUsedUnion432 w Gamma Q)
    (q:Link n×Fin 3)(hq:q∈w.patch i):
    ∃k∈Gamma,nativeCenteredParent (m:=m) L q.1.1∈ordinaryOutputCompleteSupport L
      (actualOldNativeCurrentPacketCompleteDecorate432 w L F CF CC (tokens k) (P k) (base k)):=by
  rw [actualOldNativeCurrentPacketUsedUnionEq432] at hi
  obtain ⟨k,hk,hk'⟩:=Finset.mem_biUnion.mp hi
  exact ⟨k,hk,actualOldNativeCurrentPacketCompleteUsedAnchor432 w L F CF CC (tokens k) (P k) (base k) i hk' q hq⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCurrentPacketUsedUnionEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCurrentPacketUnionWindowSupport432
