import ActualOldNativeCompressionRootTokenAnchor432
import ActualOldNativePostAttachRoleCore432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
  XuGap.ActualRepairReferenceCell851
open OriginalActualCompletePathMatrix948
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read I:Type}[Fintype I][DecidableEq I]
variable (raw flat:ActualOldNativeRootContourFamily432 (ActualOldNativeSpinCompression432 n m) Read)
variable (matchPath:∀i,(raw.bank 0).Path i i≃(flat.bank 0).Path i i)
variable (L:ℕ)(lo hi:ℝ)(keep:Finset (ActualOldNativePhysicalContourRootKey432 raw))

theorem actualOldNativePhysicalContourPathAnchor432
    (g:(NativeSite m×Fin 4)×Fin 3)
    (q:(actualOldNativePhysicalContourFiniteBank432 raw flat matchPath L lo hi keep).Path g g):
    actualOldNativeCompressionRootParent432 L q.val.val.1=g.1.1:=
  congrArg (fun x:(NativeSite m×Fin 4)×Fin 3=>x.1.1) q.property.2

variable (w:Windows I (Link n×Fin 3))
variable {FineCell CoarseCell:Type}
theorem actualOldNativePhysicalContourCompletePathAnchor432
    (g:(NativeSite m×Fin 4)×Fin 3)
    (q:(actualOldNativePhysicalContourFiniteBank432 raw flat matchPath L lo hi keep).Path g g)
    (F:ActualAuxiliaryForestPaths n)
    (CF:CellComplex (n:=n) (Cell:=FineCell))(CC:CellComplex (n:=m) (Cell:=CoarseCell))
    (D:ActualOrdinaryDecoratedRead n m)(tokens:List (ActualOldPhysicalRead432 n m))
    (P:ActualOldCurrentReadPacket432 n m I)
    (ht:actualOldNativeCompressionRootToken432 q.val.val.1∈tokens):
    g.1.1∈ordinaryOutputCompleteSupport L
      (actualOldNativeCurrentPacketCompleteDecorate432 w L F CF CC tokens P D):=by
  rw [←actualOldNativePhysicalContourPathAnchor432 raw flat matchPath L lo hi keep g q]
  exact actualOldNativeCompressionRootCompleteTokenAnchor432 w L F CF CC q.val.val.1 D tokens P ht
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalContourPathAnchor432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalContourCompletePathAnchor432
