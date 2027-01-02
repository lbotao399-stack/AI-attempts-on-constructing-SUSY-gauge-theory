import ActualOldIncomingFlagReadCore432
import ActualOldRegisteredSelectorStructuralReads432
import ActualOldNativePacketHeldAffineCurrentReadEq432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualNativeCurvatureChord851
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {n m:ℕ}[NeZero n][NeZero m]{I Key R:Type}
 [Fintype I][DecidableEq I][Fintype Key][DecidableEq Key][Fintype R]
variable (w:Windows I (Link n×Fin 3))(P:Key→ActualOldCurrentReadPacket432 n m I)
variable (A:Rows (Link n×Fin 3) R)(g:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)
local notation "Used" => actualOldNativeAllPacketUsed432 w P
variable (z z':actualOldNativeAllPacketUsed432 w P→ℝ)(unused unused':I→ℝ)(k:Key)
local notation "U" => actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion Used z unused)
local notation "V" => actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion Used z' unused')
variable (hRead:∀i:actualOldComponentCoordinates432 w (P k).raw (P k).z,
      z (actualOldNativeVertexUsedEmbedding432 w P k i)=
      z' (actualOldNativeVertexUsedEmbedding432 w P k i))
def actualOldNativePacketIncomingFlagReadEq432 (tIn:ℝ)(x:Site n)
    (hRaw:actualOldIncomingFlagCompleteReads432 x⊆(P k).raw):=
  actualOldIncomingFlagCompleteReadEq432 U V tIn x
    (fun e he=>actualOldNativePacketHeldRawReadEq432 w P A g Ubar UF frozen z z' unused unused' k hRead e (hRaw he))

def actualOldNativePacketRegisteredFaceReadEq432(p:RegisteredFace n)
    (hRaw:actualOldRegisteredFaceReads432 p⊆(P k).raw):=
  actualOldRegisteredFaceReadEq432 U V p
    (fun e he=>actualOldNativePacketHeldRawReadEq432 w P A g Ubar UF frozen z z' unused unused' k hRead e (hRaw he))

def actualOldNativePacketSelectorReadEq432(t rsel:ℝ)(p:RegisteredFace n)
    (hRaw:actualOldSelectorTestReads432 t rsel p⊆(P k).raw):=
  actualOldSelectorStructuralReadEq432 U V t rsel p
    (fun e he=>actualOldNativePacketHeldRawReadEq432 w P A g Ubar UF frozen z z' unused unused' k hRead e (hRaw he))

-- Exact original held relative radius: Euclidean norm of all three active
-- color components, same L-window mean and standardized coordinate.
def actualOldNativePacketHeldProfileRadius432 (zz:I→ℝ)(e:Link n):ℝ:=
  Real.sqrt (∑c:Fin 3,(actualHeldCoordinate w A g zz (e,c))^2)

include hRead in
theorem actualOldNativePacketHeldProfileRadiusReadEq432 (e:Link n)
    (he:e∈(P k).raw):
    actualOldNativePacketHeldProfileRadius432 w A g (actualHeldCompletion Used z unused) e=
      actualOldNativePacketHeldProfileRadius432 w A g (actualHeldCompletion Used z' unused') e:=by
  unfold actualOldNativePacketHeldProfileRadius432
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  rw [actualOldNativePacketHeldCoordinateReadEq432 w P A g z z' unused unused' k hRead (e,c) he]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePacketIncomingFlagReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativePacketRegisteredFaceReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativePacketSelectorReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativePacketHeldProfileRadiusReadEq432
