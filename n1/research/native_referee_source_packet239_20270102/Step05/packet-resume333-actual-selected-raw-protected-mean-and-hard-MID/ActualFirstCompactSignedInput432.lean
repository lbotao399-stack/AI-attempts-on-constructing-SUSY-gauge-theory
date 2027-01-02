import ActualFirstCompactNativeMIDInput432
import ActualOldNativeSignedPhysicalFieldRead432
import ActualOldCompactExpNegInvCore432

/-! Original actual signed 384-channel stored read of a flat compact
input: positive links unchanged, negative physical predecessor
reads carry the literal Lie minus and exact compact inverse. This
applies to the actual native hard MID log field, with true finite
numbered input derivative and no differentiated chart selection. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open scoped Topology ContDiff
open Filter
noncomputable section
variable {n:ℕ}[NeZero n]

def actualFirstCompactSignedInput432(h:ActualOldNativeSignedPhysicalChannel432)(A:ActualFrameInput n):ActualFrameInput n:=
  fun q=>if h.2 q.1.2 then A (actualOldNativeSignedPhysicalStored432 h q.1,q.2)
    else -A (actualOldNativeSignedPhysicalStored432 h q.1,q.2)

theorem actualFirstCompactSignedInsertedField432(h:ActualOldNativeSignedPhysicalChannel432)(A:ActualFrameInput n):
    actualOldNativeSignedPhysicalField432 h (actualOldPhysicalInsertedField432 (fun _=>1) A)=
      actualOldPhysicalInsertedField432 (fun _=>1) (actualFirstCompactSignedInput432 h A):=by
  funext e
  unfold actualOldNativeSignedPhysicalField432 actualOldPhysicalInsertedField432 actualFirstCompactSignedInput432
  by_cases he:h.2 e.2
  · simp [he]
  · simp only [he,Bool.false_eq_true,if_false,mul_one]
    rw [actualOldFrameExpGroupNegInv432]

theorem actualFirstCompactSignedInputZero432(h:ActualOldNativeSignedPhysicalChannel432):
    actualFirstCompactSignedInput432 h (0:ActualFrameInput n)=0:=by
  funext q
  unfold actualFirstCompactSignedInput432
  split_ifs <;> simp

theorem actualFirstCompactSignedInputTangent432(h:ActualOldNativeSignedPhysicalChannel432)
    (q:ℝ→ActualFrameInput n)(A:ActualFrameInput n)(hd:HasDerivAt q A 0):
    HasDerivAt (fun t=>actualFirstCompactSignedInput432 h (q t)) (actualFirstCompactSignedInput432 h A) 0:=by
  apply hasDerivAt_pi.mpr
  intro z
  unfold actualFirstCompactSignedInput432
  by_cases hz:h.2 z.1.2
  · simp only [hz,if_true]
    exact hasDerivAt_pi.mp hd (actualOldNativeSignedPhysicalStored432 h z.1,z.2)
  · simp only [hz,if_false]
    exact (hasDerivAt_pi.mp hd (actualOldNativeSignedPhysicalStored432 h z.1,z.2)).neg
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstCompactSignedInsertedField432
#print axioms Step17Source.Occupied.Marked.actualFirstCompactSignedInputTangent432
