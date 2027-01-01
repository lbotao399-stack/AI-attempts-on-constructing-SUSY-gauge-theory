import Step05ActualNativeUniformIScaledGradientJet432
import Step05ActualNativeUniformIFrameProjectionMaps432

/-! Actual completed frame equation Y, all positive order joint jets
uniform before frame roster I and period/L. The true scaled gradient
normalized role mean avoids |I| cost, and actual frameP and complement
matrix maps act by their established sup norm. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator ContDiff
open Filter Topology
set_option maxHeartbeats 2000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z"=>FrameVec I
local notation "B"=>ActualOldBasedMatrixBank432 I
local notation "X"=>B×Z

theorem rawTopNativeActualCompletedYScaledRead432:
    (fun az:X=>actualOldBasedFrameY432 az.1 az.2)=
      (fun az:X=>actualOldFrameMatrixMap432 (frameP (I:=I))
        (rawTopNativeActualGradientScaled432 (rawTopNativeActualJointFrameProjection432 az))+
        rawTopNativeActualJointFrameComplement432 az):=by
  funext az
  simp only [Function.comp_apply,Pi.add_apply,rawTopNativeActualGradientScaled432,
    rawTopNativeActualJointFrameProjection432,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply,
    rawTopNativeActualJointFrameComplement432,actualOldFrameMatrixMapRead432]
  unfold actualOldBasedFrameY432
  rw [Matrix.mulVec_smul] <;> rfl


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualCompletedYScaledRead432
