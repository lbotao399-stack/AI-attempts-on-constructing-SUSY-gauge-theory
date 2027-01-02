import ActualOldNativeSelectedPacketFactorProduct432
import ActualOldComponentHeldRawAgreement432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{I Key R:Type}
  [Fintype I][DecidableEq I][Fintype Key][DecidableEq Key][Fintype R]
variable (w:Windows I (Link n×Fin 3))(P:Key→ActualOldCurrentReadPacket432 n m I)

theorem actualOldNativePacketHeldRawReadEq432
    (A:Rows (Link n×Fin 3) R)(g:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)
    (z z':actualOldNativeAllPacketUsed432 w P→ℝ)(unused unused':I→ℝ)(k:Key)
    (hRead:∀i:actualOldComponentCoordinates432 w (P k).raw (P k).z,
      z (actualOldNativeVertexUsedEmbedding432 w P k i)=
      z' (actualOldNativeVertexUsedEmbedding432 w P k i))
    (e:Link n)(he:e∈(P k).raw):
    actualHeldNativeField w A g Ubar UF frozen
      (actualHeldCompletion (actualOldNativeAllPacketUsed432 w P) z unused) e=
    actualHeldNativeField w A g Ubar UF frozen
      (actualHeldCompletion (actualOldNativeAllPacketUsed432 w P) z' unused') e:=by
  apply actualHeldNativeField_local
  intro i hi
  have hLocal:i∈actualOldComponentCoordinates432 w (P k).raw (P k).z:=
    actualOldComponent_raw_mem432 w (P k).raw (P k).z i (by rwa [hi])
  let j:actualOldComponentCoordinates432 w (P k).raw (P k).z:=⟨i,hLocal⟩
  let u:=actualOldNativeVertexUsedEmbedding432 w P k j
  have hu:i∈actualOldNativeAllPacketUsed432 w P:=u.property
  simp only [actualHeldCompletion,dif_pos hu]
  exact hRead j

theorem actualOldNativePacketExplicitZReadEq432
    (z z':actualOldNativeAllPacketUsed432 w P→ℝ)(unused unused':I→ℝ)(k:Key)
    (hRead:∀i:actualOldComponentCoordinates432 w (P k).raw (P k).z,
      z (actualOldNativeVertexUsedEmbedding432 w P k i)=
      z' (actualOldNativeVertexUsedEmbedding432 w P k i))
    (i:I)(hi:i∈(P k).z):
    actualHeldCompletion (actualOldNativeAllPacketUsed432 w P) z unused i=
      actualHeldCompletion (actualOldNativeAllPacketUsed432 w P) z' unused' i:=by
  have hLocal:=actualOldComponent_Z_mem432 w (P k).raw (P k).z i hi
  let j:actualOldComponentCoordinates432 w (P k).raw (P k).z:=⟨i,hLocal⟩
  let u:=actualOldNativeVertexUsedEmbedding432 w P k j
  have hu:i∈actualOldNativeAllPacketUsed432 w P:=u.property
  simp only [actualHeldCompletion,dif_pos hu]
  exact hRead j
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePacketHeldRawReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativePacketExplicitZReadEq432
