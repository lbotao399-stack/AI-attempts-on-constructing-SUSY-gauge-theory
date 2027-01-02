import ActualOldNativePacketHeldRawAndExplicitZReadEq432
import ActualOldNativePhysicalTokenReadAgreement432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{I Key R:Type}
  [Fintype I][DecidableEq I][Fintype Key][DecidableEq Key][Fintype R]
variable (w:Windows I (Link n×Fin 3))(P:Key→ActualOldCurrentReadPacket432 n m I)
variable {FineCell CoarseCell:Type}(L:ℕ)(F:ActualAuxiliaryForestPaths n)
variable (CF:CellComplex (n:=n) (Cell:=FineCell))(CC:CellComplex (n:=m) (Cell:=CoarseCell))
variable (tokens:Key→List (ActualOldPhysicalRead432 n m))
def actualOldNativePacketRawTokenAgreement432
    (A:Rows (Link n×Fin 3) R)(g:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)
    (U:Config m)(unused unused':I→ℝ):=
  let Q:=fun k:Key=>actualOldNativeCurrentPacketComplete432 L F CF CC (tokens k) (P k)
  fun (z z':actualOldNativeAllPacketUsed432 w Q→ℝ) (k:Key)
      (hRead:∀i:actualOldComponentCoordinates432 w (Q k).raw (Q k).z,
        z (actualOldNativeVertexUsedEmbedding432 w Q k i)=
        z' (actualOldNativeVertexUsedEmbedding432 w Q k i)) =>
    let V:=actualHeldNativeField w A g Ubar UF frozen
      (actualHeldCompletion (actualOldNativeAllPacketUsed432 w Q) z unused)
    let V':=actualHeldNativeField w A g Ubar UF frozen
      (actualHeldCompletion (actualOldNativeAllPacketUsed432 w Q) z' unused')
    actualOldNativePhysicalTokenRawAgreementFromFull432 F CF CC L V V' U U
      (tokens k) (P k).raw (P k).held
      (fun l hl=>actualOldNativePacketHeldRawReadEq432 w Q A g Ubar UF frozen z z' unused unused' k hRead l hl)
      (fun _ _=>rfl)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePacketRawTokenAgreement432
