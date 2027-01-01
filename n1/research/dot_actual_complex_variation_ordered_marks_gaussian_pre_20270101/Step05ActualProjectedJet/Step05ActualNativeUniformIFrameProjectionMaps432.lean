import Step05ActualNativeUniformIFrameMatrixMapNorm432
import Mathlib.Analysis.Normed.Operator.Prod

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

def rawTopNativeActualJointFrameProjection432:X→L[ℝ]X:=
  (ContinuousLinearMap.fst ℝ B Z).prod
    ((actualOldFrameMatrixMap432 frameP).comp (ContinuousLinearMap.snd ℝ B Z))

theorem rawTopNativeActualJointFrameProjectionNorm432:
    ‖rawTopNativeActualJointFrameProjection432 (I:=I)‖≤2:=by
  unfold rawTopNativeActualJointFrameProjection432
  rw [ContinuousLinearMap.opNorm_prod]
  change max ‖ContinuousLinearMap.fst ℝ B Z‖
    ‖(actualOldFrameMatrixMap432 (frameP (I:=I))).comp (ContinuousLinearMap.snd ℝ B Z)‖ ≤2
  apply max_le
  · exact (ContinuousLinearMap.norm_fst_le _ _ _).trans (by norm_num)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul ((rawTopNativeActualFrameMatrixMapNorm432 (frameP (I:=I))).trans actualOldNativeFramePNorm432)
      (ContinuousLinearMap.norm_snd_le _ _ _) (norm_nonneg _) (by norm_num)).trans_eq (by ring)

def rawTopNativeActualJointFrameComplement432:X→L[ℝ]Z:=
  (actualOldFrameMatrixMap432 (1-frameP)).comp (ContinuousLinearMap.snd ℝ B Z)

theorem rawTopNativeActualJointFrameComplementNorm432:
    ‖rawTopNativeActualJointFrameComplement432 (I:=I)‖≤1:=by
  unfold rawTopNativeActualJointFrameComplement432
  have hMean:‖(1-frameP:Matrix (FrameSlot I) (FrameSlot I) ℝ)‖≤1:=by
    rw [frameP_eq,sub_sub_cancel]
    exact actualOldNativeFrameMeanNorm432
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_mul ((rawTopNativeActualFrameMatrixMapNorm432 (1-frameP:Matrix (FrameSlot I) (FrameSlot I) ℝ)).trans hMean)
    (ContinuousLinearMap.norm_snd_le _ _ _) (norm_nonneg _) (by norm_num)).trans_eq (by ring)


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualJointFrameProjectionNorm432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualJointFrameComplementNorm432
