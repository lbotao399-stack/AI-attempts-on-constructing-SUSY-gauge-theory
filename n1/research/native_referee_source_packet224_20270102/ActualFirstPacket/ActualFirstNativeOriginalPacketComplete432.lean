import ActualFirstNativeW1OriginalTokenMap432
/-! Actual selected first Γ packet retains original mandatory and ratio
provenance P (including raw2N, explicit Z, tag and determinant columns)
and appends genuine W1 ordered-role read roster before local marginal. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairReferenceCell851
  XuGap.ActualOrdinaryProjectedComponentWindow851
noncomputable section
variable (N M:ℕ+) (cutF:Paper.Lattice (N*2)) (cutN:Paper.Lattice N)
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : NeZero (N*2).val := ⟨(N*2).ne_zero⟩
variable {FineCell CoarseCell:Type}
variable (CF:CellComplex (n := (N*2).val) (Cell := FineCell))
variable (CC:CellComplex (n := M.val) (Cell := CoarseCell))
variable (forest:ActualAuxiliaryForestPaths N.val) (L:ℕ)
variable {I:Type}[Fintype I][DecidableEq I]

def actualFirstNativeOriginalPacketComplete432(r:List (ActualFirstPhysicalRead432 N M))
    (P:ActualOldCurrentReadPacket432 (N*2).val M.val I):ActualOldCurrentReadPacket432 (N*2).val M.val I := by
  classical
  exact {P with
    raw := P.raw∪r.toFinset.biUnion (actualFirstNativeOriginalTokenRawReads432 N M cutF cutN CF forest)
    held := P.held∪r.toFinset.biUnion (actualFirstNativeOriginalTokenHeldReads432 N M CC L) }

theorem actualFirstNativeOriginalPacketRawMem432(r:List (ActualFirstPhysicalRead432 N M))
    (P:ActualOldCurrentReadPacket432 (N*2).val M.val I) (t:ActualFirstPhysicalRead432 N M) (ht:t∈r):
    actualFirstNativeOriginalTokenRawReads432 N M cutF cutN CF forest t⊆
      (actualFirstNativeOriginalPacketComplete432 N M cutF cutN CF CC forest L r P).raw := by
  classical
  intro q hq
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t,List.mem_toFinset.mpr ht,hq⟩)
theorem actualFirstNativeOriginalPacketHeldMem432(r:List (ActualFirstPhysicalRead432 N M))
    (P:ActualOldCurrentReadPacket432 (N*2).val M.val I) (t:ActualFirstPhysicalRead432 N M) (ht:t∈r):
    actualFirstNativeOriginalTokenHeldReads432 N M CC L t⊆
      (actualFirstNativeOriginalPacketComplete432 N M cutF cutN CF CC forest L r P).held := by
  classical
  intro q hq
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t,List.mem_toFinset.mpr ht,hq⟩)

theorem actualFirstNativeOriginalPacketPreserves432(r:List (ActualFirstPhysicalRead432 N M))
    (P:ActualOldCurrentReadPacket432 (N*2).val M.val I):
    let Q := actualFirstNativeOriginalPacketComplete432 N M cutF cutN CF CC forest L r P
    P.raw⊆Q.raw∧P.held⊆Q.held∧Q.z=P.z∧Q.columns=P.columns∧
      Q.siteTags=P.siteTags∧Q.bondTags=P.bondTags := by
  exact ⟨Finset.subset_union_left,Finset.subset_union_left,rfl,rfl,rfl,rfl⟩

def actualFirstNativeOriginalPacketDecorate432(w:Windows I (Link (N*2).val×Fin 3))
    (r:List (ActualFirstPhysicalRead432 N M))
    (P:ActualOldCurrentReadPacket432 (N*2).val M.val I) (D:ActualOrdinaryDecoratedRead (N*2).val M.val):
    ActualOrdinaryDecoratedRead (N*2).val M.val := by
  classical
  let Q := actualFirstNativeOriginalPacketComplete432 N M cutF cutN CF CC forest L r P
  let D0 := actualOldCurrentReadPacketDecorate432 w Q D
  exact {D0 with
    base := D0.base∪r.toFinset.biUnion (actualFirstNativeOriginalTokenRawSites432 N M cutF cutN)
    outputSupport := D0.outputSupport∪r.toFinset.biUnion (actualFirstNativeOriginalTokenCoarseSites432 N M) }

theorem actualFirstNativeOriginalPacketWindowMem432(w:Windows I (Link (N*2).val×Fin 3))
    (r:List (ActualFirstPhysicalRead432 N M)) (P:ActualOldCurrentReadPacket432 (N*2).val M.val I)
    (D:ActualOrdinaryDecoratedRead (N*2).val M.val)
    (i:I) (hi:i∈actualOldComponentCoordinates432 w
      (actualFirstNativeOriginalPacketComplete432 N M cutF cutN CF CC forest L r P).raw P.z)
    (q:Link (N*2).val×Fin 3) (hq:q∈w.patch i):
    q.1.1∈(actualFirstNativeOriginalPacketDecorate432 N M cutF cutN CF CC forest L w r P D).windowReads := 
  actualOldCurrentReadPacketWindowMem432 w
    (actualFirstNativeOriginalPacketComplete432 N M cutF cutN CF CC forest L r P) D i hi q hq

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeOriginalPacketRawMem432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeOriginalPacketHeldMem432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeOriginalPacketPreserves432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeOriginalPacketWindowMem432
