import ActualOldNativeRawCompletedHessianRead432
import ActualOldNativeRawFrameProjectionBudget432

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

theorem rawTopNativeActualFrameMatrixMapNorm432(M:Matrix (FrameSlot I) (FrameSlot I) ℝ):
    ‖actualOldFrameMatrixMap432 M‖≤‖M‖:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M)
  intro z
  rw [actualOldFrameMatrixMapRead432]
  exact Matrix.linfty_opNorm_mulVec M z


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualFrameMatrixMapNorm432
