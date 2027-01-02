import ActualOldNativeSelectedPacketFactorProduct432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
variable {n m:ℕ}[NeZero n][NeZero m]{I Key Prim:Type}
  [Fintype I][DecidableEq I][Fintype Key][DecidableEq Key][Fintype Prim]
variable (w:Windows I (Link n×Fin 3))(P:Key→ActualOldCurrentReadPacket432 n m I)
variable (keyOf:Prim→Key)
variable (v:Prim→(actualOldNativeAllPacketUsed432 w P→ℝ)→ℂ)

def actualOldNativePacketCoordinateCompletion432(k:Key)
    (z:actualOldComponentCoordinates432 w (P k).raw (P k).z→ℝ):
    actualOldNativeAllPacketUsed432 w P→ℝ:=
  fun i=>if h:i.val∈actualOldComponentCoordinates432 w (P k).raw (P k).z then z ⟨i.val,h⟩ else 0

theorem actualOldNativePacketCoordinateCompletionLive432(k:Key)
    (z:actualOldNativeAllPacketUsed432 w P→ℝ)
    (i:actualOldComponentCoordinates432 w (P k).raw (P k).z):
    actualOldNativePacketCoordinateCompletion432 w P k
      (fun j=>z (actualOldNativeVertexUsedEmbedding432 w P k j))
      (actualOldNativeVertexUsedEmbedding432 w P k i)=
      z (actualOldNativeVertexUsedEmbedding432 w P k i):=by
  simp [actualOldNativePacketCoordinateCompletion432,actualOldNativeVertexUsedEmbedding432,i.property]

def actualOldNativePrimitiveVertexFactor432 (k:Key)
    (z:actualOldComponentCoordinates432 w (P k).raw (P k).z→ℝ):ℂ:=
  ∏q:{q:Prim // keyOf q=k},v q.val (actualOldNativePacketCoordinateCompletion432 w P k z)

theorem actualOldNativePrimitiveVertexProductExact432
    (hRead:∀q z z',(∀i:actualOldComponentCoordinates432 w (P (keyOf q)).raw (P (keyOf q)).z,
      z (actualOldNativeVertexUsedEmbedding432 w P (keyOf q) i)=
      z' (actualOldNativeVertexUsedEmbedding432 w P (keyOf q) i))→v q z=v q z')
    (z:actualOldNativeAllPacketUsed432 w P→ℝ):
    (∏q:Prim,v q z)=actualOldNativeFullSelectedPacketProduct432 w P
      (actualOldNativePrimitiveVertexFactor432 w P keyOf v) z:=by
  classical
  unfold actualOldNativeFullSelectedPacketProduct432 actualOldNativePrimitiveVertexFactor432
  let e:=Equiv.sigmaFiberEquiv keyOf
  rw [←e.prod_comp,Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro k _
  apply Finset.prod_congr rfl
  intro q _
  rcases q with ⟨q,hq⟩
  subst k
  change v q z=v q (actualOldNativePacketCoordinateCompletion432 w P (keyOf q)
    (fun i=>z (actualOldNativeVertexUsedEmbedding432 w P (keyOf q) i)))
  apply hRead q
  intro i
  exact (actualOldNativePacketCoordinateCompletionLive432 w P (keyOf q) z i).symm
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePacketCoordinateCompletionLive432
#print axioms Step17Source.Occupied.Marked.actualOldNativePrimitiveVertexProductExact432
