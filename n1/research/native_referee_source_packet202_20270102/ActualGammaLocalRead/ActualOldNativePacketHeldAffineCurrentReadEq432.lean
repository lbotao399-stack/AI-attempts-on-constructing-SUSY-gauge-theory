import ActualOldNativePacketHeldRawAndExplicitZReadEq432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{I Key R:Type}
 [Fintype I][DecidableEq I][Fintype Key][DecidableEq Key][Fintype R]
variable (w:Windows I (Link n×Fin 3))(P:Key→ActualOldCurrentReadPacket432 n m I)
variable (A:Rows (Link n×Fin 3) R)(g:ℝ)
variable (z z':actualOldNativeAllPacketUsed432 w P→ℝ)(unused unused':I→ℝ)(k:Key)
variable (hRead:∀i:actualOldComponentCoordinates432 w (P k).raw (P k).z,
      z (actualOldNativeVertexUsedEmbedding432 w P k i)=
      z' (actualOldNativeVertexUsedEmbedding432 w P k i))
include hRead in
theorem actualOldNativePacketHeldCoordinateReadEq432
    (q:Link n×Fin 3)(hq:q.1∈(P k).raw):
    actualHeldCoordinate w A g (actualHeldCompletion (actualOldNativeAllPacketUsed432 w P) z unused) q=
    actualHeldCoordinate w A g (actualHeldCompletion (actualOldNativeAllPacketUsed432 w P) z' unused') q:=by
  classical
  unfold actualHeldCoordinate
  split
  · rename_i h
    let i:=Classical.choose h
    have hi:(w.loc i).1∈(P k).raw:=by rw [Classical.choose_spec h];exact hq
    have hm:=actualOldComponent_raw_mem432 w (P k).raw (P k).z i hi
    let j:actualOldComponentCoordinates432 w (P k).raw (P k).z:=⟨i,hm⟩
    let u:=actualOldNativeVertexUsedEmbedding432 w P k j
    have hu:i∈actualOldNativeAllPacketUsed432 w P:=u.property
    have hu' : Classical.choose h ∈ actualOldNativeAllPacketUsed432 w P := hu
    simp only [actualHeldCompletion,dif_pos hu']
    exact congrArg (fun x => w.mean A (Classical.choose h)+g*x) (hRead j)
  · rfl

-- Literal original current, same weighted L and f. Exact at fixed A0 rows and
-- the original active gauge displacement g=(sqrt y)^-1; no per-owner fit.
def actualOldNativePacketHeldAffineCurrent432 (z0:I→ℝ)(r:R):ℝ:=
  (∑q:Link n×Fin 3,A.L r q*actualHeldCoordinate w A g z0 q)+A.f r

include hRead in
theorem actualOldNativePacketHeldAffineCurrentReadEq432
    (r:R)(hRow:∀q:Link n×Fin 3,A.L r q≠0→q.1∈(P k).raw):
    actualOldNativePacketHeldAffineCurrent432 w A g
      (actualHeldCompletion (actualOldNativeAllPacketUsed432 w P) z unused) r=
    actualOldNativePacketHeldAffineCurrent432 w A g
      (actualHeldCompletion (actualOldNativeAllPacketUsed432 w P) z' unused') r:=by
  classical
  unfold actualOldNativePacketHeldAffineCurrent432
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  by_cases h:A.L r q=0
  · simp [h]
  · rw [actualOldNativePacketHeldCoordinateReadEq432 w P A g z z' unused unused' k hRead q (hRow q h)]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePacketHeldCoordinateReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativePacketHeldAffineCurrentReadEq432
