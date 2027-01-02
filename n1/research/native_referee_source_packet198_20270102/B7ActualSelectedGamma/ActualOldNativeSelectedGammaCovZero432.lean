import ActualOldNativeCurrentPacketDistinctComponentsCovZero432
import ActualOldNativeSelectedBankReadInsert432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
  XuGap.ActualRepairReferenceCell851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
variable {n m:ℕ}[NeZero n][NeZero m]{I Key R:Type}
  [Fintype I][DecidableEq I][Fintype Key][DecidableEq Key][Fintype R]

def actualOldNativeOrdinaryComponentMembers432 (L:ℕ)(D:Key→ActualOrdinaryDecoratedRead n m)(k:Key):Finset Key:=by
  classical
  exact Finset.univ.filter fun l=>
    (actualOrdinaryProjectedComponents D L).connectedComponentMk l=
      (actualOrdinaryProjectedComponents D L).connectedComponentMk k

theorem actualOldNativeOrdinaryComponentMembersSep432 (L:ℕ)(D:Key→ActualOrdinaryDecoratedRead n m)
    (a b:Key)
    (hab:(actualOrdinaryProjectedComponents D L).connectedComponentMk a≠
      (actualOrdinaryProjectedComponents D L).connectedComponentMk b)
    (k:Key)(hk:k∈actualOldNativeOrdinaryComponentMembers432 L D a)
    (l:Key)(hl:l∈actualOldNativeOrdinaryComponentMembers432 L D b):
    (actualOrdinaryProjectedComponents D L).connectedComponentMk k≠
    (actualOrdinaryProjectedComponents D L).connectedComponentMk l:=by
  classical
  have hk':=(Finset.mem_filter.mp hk).2
  have hl':=(Finset.mem_filter.mp hl).2
  intro h
  exact hab (hk'.symm.trans (h.trans hl'))

variable {Seed Rest:Type}[DecidableEq Seed][DecidableEq Rest]
variable {FineCell CoarseCell:Type}
def actualOldNativeSelectedGammaCovZero432
    (B:Finset (Seed⊕Rest))(hull:Seed→Finset (NativeSite m))
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (L:ℕ)(F:ActualAuxiliaryForestPaths n)
    (CF:CellComplex (n:=n) (Cell:=FineCell))(CC:CellComplex (n:=m) (Cell:=CoarseCell))
    (P:{k:Seed⊕Rest // k∈B}→ActualOldCurrentReadPacket432 n m I)
    (tokens:{k:Seed⊕Rest // k∈B}→List (ActualOldPhysicalRead432 n m))
    (base:{k:Seed⊕Rest // k∈B}→ActualOrdinaryDecoratedRead n m)
    (a b:{k:Seed⊕Rest // k∈B}) :=
  let read0 : {k:Seed⊕Rest // k∈B}→ActualOrdinaryDecoratedRead n m :=
    fun k=>actualOldNativeCurrentPacketCompleteDecorate432 w L F CF CC (tokens k) (P k) (base k)
  let D : {k:Seed⊕Rest // k∈B}→ActualOrdinaryDecoratedRead n m :=
    actualOldNativeSelectedBankReadInsert432 B hull read0
  let Gamma := actualOldNativeOrdinaryComponentMembers432 L D a
  let Delta := actualOldNativeOrdinaryComponentMembers432 L D b
  fun (hab:(actualOrdinaryProjectedComponents D L).connectedComponentMk a≠
        (actualOrdinaryProjectedComponents D L).connectedComponentMk b) =>
    actualOldNativeCurrentPacketDistinctComponentsCovZero432 w A L F CF CC P tokens base D Gamma Delta
      (fun k=>actualOldNativeSelectedBankReadInsertSubset432 B hull read0 L k)
      (actualOldNativeOrdinaryComponentMembersSep432 L D a b hab)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOrdinaryComponentMembersSep432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedGammaCovZero432
