import ActualOldCurrentReadPacketWindowCore432
import ActualOldNativeFirstPhysicalContourFiniteBank432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
  XuGap.ActualRepairReferenceCell851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{I:Type}[Fintype I][DecidableEq I]
def actualOldNativeCompressionRootToken432 (i:ActualOldNativeSpinCompression432 n m):ActualOldPhysicalRead432 n m:=
  match i with
  | .inl f=>.fineSite f.val.1
  | .inr g=>.coarseSite g.val.1

theorem actualOldNativeCompressionRootTokenAnchor432 (L:ℕ)
    (i:ActualOldNativeSpinCompression432 n m)
    (D:ActualOrdinaryDecoratedRead n m)(tokens:List (ActualOldPhysicalRead432 n m))
    (raw:Finset (Link n))(held:Finset (Link m))
    (hi:actualOldNativeCompressionRootToken432 i∈tokens):
    actualOldNativeCompressionRootParent432 L i∈ordinaryOutputCompleteSupport L
      (actualOldOrdinaryDecorateOwnerRead432 D tokens raw held):=by
  cases i with
  | inl f=>
    have hf:=actualOldOrdinaryDecorateOwnerFineSite432 D tokens raw held f.val.1 hi
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f.val.1,hf,rfl⟩)
  | inr g=>
    exact actualOldOrdinaryDecorateOwnerCoarseSite432 D tokens raw held L g.val.1 hi

variable (w:Windows I (Link n×Fin 3))
variable {FineCell CoarseCell:Type}
theorem actualOldNativeCompressionRootCompleteTokenAnchor432 (L:ℕ)
    (F:ActualAuxiliaryForestPaths n)
    (CF:CellComplex (n:=n) (Cell:=FineCell))(CC:CellComplex (n:=m) (Cell:=CoarseCell))
    (i:ActualOldNativeSpinCompression432 n m)
    (D:ActualOrdinaryDecoratedRead n m)(tokens:List (ActualOldPhysicalRead432 n m))
    (P:ActualOldCurrentReadPacket432 n m I)
    (hi:actualOldNativeCompressionRootToken432 i∈tokens):
    actualOldNativeCompressionRootParent432 L i∈ordinaryOutputCompleteSupport L
      (actualOldNativeCurrentPacketCompleteDecorate432 w L F CF CC tokens P D):=by
  exact actualOldNativeCompressionRootTokenAnchor432 L i _ tokens _ _ hi
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompressionRootTokenAnchor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompressionRootCompleteTokenAnchor432
