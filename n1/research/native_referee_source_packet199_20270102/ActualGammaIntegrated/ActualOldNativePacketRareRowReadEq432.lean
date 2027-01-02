import ActualOldNativePacketHeldRawAndExplicitZReadEq432
import ActualOldNativeLocalAssignmentScalarFactors432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedComponentIntegrated851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{I Key κ χ:Type}
  [Fintype I][DecidableEq I][Fintype Key][DecidableEq Key][Fintype χ]
variable (w:Windows I (Link n×Fin 3))(P:Key→ActualOldCurrentReadPacket432 n m I)
variable (e:κ×χ↪actualOldNativeAllPacketUsed432 w P)(R:ℝ)(key:κ→Key)
theorem actualOldNativePacketRareRowReadEq432(j:κ)
    (hZ:∀c:χ,(e (j,c)).val∈(P (key j)).z)
    (z z':actualOldNativeAllPacketUsed432 w P→ℝ)
    (hRead:∀i:actualOldComponentCoordinates432 w (P (key j)).raw (P (key j)).z,
      z (actualOldNativeVertexUsedEmbedding432 w P (key j) i)=
      z' (actualOldNativeVertexUsedEmbedding432 w P (key j) i)):
    actualOldNativeRareRowFactor432 e R j z=actualOldNativeRareRowFactor432 e R j z':=by
  classical
  have hs:∀c:χ,z (e (j,c))=z' (e (j,c)):=by
    intro c
    have hm:=actualOldComponent_Z_mem432 w (P (key j)).raw (P (key j)).z (e (j,c)).val (hZ c)
    let i:actualOldComponentCoordinates432 w (P (key j)).raw (P (key j)).z:=⟨(e (j,c)).val,hm⟩
    have he:actualOldNativeVertexUsedEmbedding432 w P (key j) i=e (j,c):=Subtype.ext rfl
    exact he ▸ hRead i
  unfold actualOldNativeRareRowFactor432
  simp_rw [hs]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePacketRareRowReadEq432
