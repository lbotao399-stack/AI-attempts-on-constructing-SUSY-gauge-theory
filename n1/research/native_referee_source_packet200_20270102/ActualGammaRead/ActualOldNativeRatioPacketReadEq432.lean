import ActualOldNativeRatioEndpointCore432
import ActualOldNativePacketHeldRawAndExplicitZReadEq432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{I Key:Type}
  [Fintype I][DecidableEq I][Fintype Key][DecidableEq Key]
variable (w:Windows I (Link n×Fin 3))
def actualOldNativeRatioReadPacket432(q:RatioLabel (Link n×Fin 3) I):
    ActualOldCurrentReadPacket432 n m I:=
  { columns:=(ratioFullReads w.loc q).toFinset
    z:=(ratioEndpoints q).toFinset }

theorem actualOldNativeRatioReadPacketEndpoint432(q:RatioLabel (Link n×Fin 3) I)(i:I)
    (hi:i∈ratioEndpoints q):i∈(actualOldNativeRatioReadPacket432 (m:=m) w q).z:=
  List.mem_toFinset.mpr hi

theorem actualOldNativeRatioReadPacketColumn432(q:RatioLabel (Link n×Fin 3) I)
    (c:Link n×Fin 3)(hc:c∈ratioFullReads w.loc q):
    c∈(actualOldNativeRatioReadPacket432 (m:=m) w q).columns:=
  List.mem_toFinset.mpr hc

def actualOldNativeRatioFullReadPacket432(q:RatioLabel (Link n×Fin 3) I)
    (extra:ActualOldCurrentReadPacket432 n m I)
    (columnSource:Link n×Fin 3→ActualOldCurrentReadPacket432 n m I):
    ActualOldCurrentReadPacket432 n m I:=
  let P:=actualOldCurrentReadPacketUnion432 extra (actualOldNativeRatioReadPacket432 w q)
  P.columns.toList.foldl (fun acc c=>actualOldCurrentReadPacketUnion432 acc (columnSource c)) P

theorem actualOldNativeCurrentPacketFoldZSubset432
    (P:ActualOldCurrentReadPacket432 n m I)(cs:List (Link n×Fin 3))
    (columnSource:Link n×Fin 3→ActualOldCurrentReadPacket432 n m I):
    P.z⊆(cs.foldl (fun acc c=>actualOldCurrentReadPacketUnion432 acc (columnSource c)) P).z:=by
  induction cs generalizing P with
  | nil=>exact Finset.Subset.rfl
  | cons c cs ih=>
    have h : P.z⊆(actualOldCurrentReadPacketUnion432 P (columnSource c)).z := Finset.subset_union_left
    exact h.trans (ih (actualOldCurrentReadPacketUnion432 P (columnSource c)))

theorem actualOldNativeRatioFullReadPacketEndpoint432(q:RatioLabel (Link n×Fin 3) I)
    (extra:ActualOldCurrentReadPacket432 n m I)
    (columnSource:Link n×Fin 3→ActualOldCurrentReadPacket432 n m I)
    (i:I)(hi:i∈ratioEndpoints q):
    i∈(actualOldNativeRatioFullReadPacket432 w q extra columnSource).z:=by
  apply actualOldNativeCurrentPacketFoldZSubset432
  exact Finset.mem_union_right _ (actualOldNativeRatioReadPacketEndpoint432 w q i hi)

variable (P:Key→ActualOldCurrentReadPacket432 n m I)
theorem actualOldNativePacketRatioMayerReadEq432
    (k:Key)(a:ℂ)(q:RatioLabel (Link n×Fin 3) I)
    (hZ:∀i∈ratioEndpoints q,i∈(P k).z)
    (z z':actualOldNativeAllPacketUsed432 w P→ℝ)(unused unused':I→ℝ)
    (hRead:∀i:actualOldComponentCoordinates432 w (P k).raw (P k).z,
      z (actualOldNativeVertexUsedEmbedding432 w P k i)=
      z' (actualOldNativeVertexUsedEmbedding432 w P k i)):
    actualOldNativeFixedCoefficientRatioMayer432 a q
      (actualHeldCompletion (actualOldNativeAllPacketUsed432 w P) z unused)=
    actualOldNativeFixedCoefficientRatioMayer432 a q
      (actualHeldCompletion (actualOldNativeAllPacketUsed432 w P) z' unused'):=by
  apply actualOldNativeFixedCoefficientRatioMayerReadEq432
  intro i hi
  exact actualOldNativePacketExplicitZReadEq432 w P z z' unused unused' k hRead i (hZ i hi)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioReadPacketEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioReadPacketColumn432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioFullReadPacketEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldNativePacketRatioMayerReadEq432
