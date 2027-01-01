import ActualOldNativePhysicalPauliInsertedCurve432
import ActualOldDirectDQColorGaugeRebound432
/-! Exact same Borel actual DQ column block with arbitrary local
fine gauge and actual coarse root gauge. Input and output are the
literal adjoint rotations of the native stored links. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualRepairCompatiblePair851
open scoped Matrix BigOperators
set_option maxHeartbeats 2500000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldNativeDirectFrameInputGaugeExpansion432(g:Site N.val→SU2)(q:ActualOldDirectCol432 N):
    actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)=
      ∑j:Fin 3,adjColor (g q.1.1) j q.2•actualOldDirectFrameInput432 N (q.1,j):=by
  funext e
  rcases e with ⟨l,c⟩
  rcases q with ⟨l0,c0⟩
  by_cases he:l=l0
  · subst l
    simp [actualOldFrameInputGauge432,actualOldRootColorRotate432,actualOldDirectFrameInput432,Finset.sum_apply,Pi.smul_apply,eq_comm]
  · simp [actualOldFrameInputGauge432,actualOldRootColorRotate432,actualOldDirectFrameInput432,Finset.sum_apply,Pi.smul_apply,he]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectFrameInputGaugeExpansion432
