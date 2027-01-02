import ActualOldNativeAllPacketUsedComponent432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 400000
variable {n m:ℕ}[NeZero n][NeZero m]{I Key:Type}
  [Fintype I][DecidableEq I][Fintype Key][DecidableEq Key]
variable (w:Windows I (Link n×Fin 3))(P:Key→ActualOldCurrentReadPacket432 n m I)

def actualOldNativeVertexUsedEmbedding432(k:Key)
    (i:actualOldComponentCoordinates432 w (P k).raw (P k).z):
    actualOldNativeAllPacketUsed432 w P:=
  ⟨i.val,by
    have hi:i.val∈(Finset.univ:Finset Key).biUnion
        (fun l=>actualOldComponentCoordinates432 w (P l).raw (P l).z):=
      Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,i.property⟩
    exact Eq.mp (congrArg (fun S:Finset I=>i.val∈S)
      (actualOldNativeCurrentPacketUsedUnionEq432 w Finset.univ P).symm) hi⟩

variable (L:ℕ)(D:Key→ActualOrdinaryDecoratedRead n m)
variable (hW:∀ k i,i∈actualOldComponentCoordinates432 w (P k).raw (P k).z→
      ∀q∈w.patch i,nativeCenteredParent (m:=m) L q.1.1∈ordinaryOutputCompleteSupport L (D k))
def actualOldNativeVertexUsedFiber432
    (c:(actualOrdinaryProjectedComponents D L).ConnectedComponent)
    (k:{k:Key // (actualOrdinaryProjectedComponents D L).connectedComponentMk k=c})
    (i:actualOldComponentCoordinates432 w (P k.val).raw (P k.val).z):
    {j:actualOldNativeAllPacketUsed432 w P // actualOldNativeAllPacketUsedComponent432 w P L D j=c}:=
  ⟨actualOldNativeVertexUsedEmbedding432 w P k.val i,
    (actualOldNativeAllPacketUsedComponentExact432 w P L D hW
      (actualOldNativeVertexUsedEmbedding432 w P k.val i) k.val i.property).trans k.property⟩

variable (f:∀k:Key,(actualOldComponentCoordinates432 w (P k).raw (P k).z→ℝ)→ℂ)
def actualOldNativeFullSelectedPacketProduct432(z:actualOldNativeAllPacketUsed432 w P→ℝ):ℂ:=
  ∏k:Key,f k (fun i=>z (actualOldNativeVertexUsedEmbedding432 w P k i))

variable [Fintype (actualOrdinaryProjectedComponents D L).ConnectedComponent]
local instance : DecidableEq (actualOrdinaryProjectedComponents D L).ConnectedComponent := Classical.decEq _
def actualOldNativeLocalSelectedPacketProduct432
    (c:(actualOrdinaryProjectedComponents D L).ConnectedComponent)
    (z:{j:actualOldNativeAllPacketUsed432 w P // actualOldNativeAllPacketUsedComponent432 w P L D j=c}→ℝ):ℂ:=
  ∏k:{k:Key // (actualOrdinaryProjectedComponents D L).connectedComponentMk k=c},
    f k.val (fun i=>z (actualOldNativeVertexUsedFiber432 w P L D hW c k i))

theorem actualOldNativeFullSelectedPacketProductExact432
    (z:actualOldNativeAllPacketUsed432 w P→ℝ):
    actualOldNativeFullSelectedPacketProduct432 w P f z=
      ∏c:(actualOrdinaryProjectedComponents D L).ConnectedComponent,
        actualOldNativeLocalSelectedPacketProduct432 w P L D hW f c (fun i=>z i.val):=by
  classical
  unfold actualOldNativeFullSelectedPacketProduct432 actualOldNativeLocalSelectedPacketProduct432
  let e:=Equiv.sigmaFiberEquiv ((actualOrdinaryProjectedComponents D L).connectedComponentMk)
  rw [←e.prod_comp]
  rw [Fintype.prod_sigma]
  rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFullSelectedPacketProductExact432
