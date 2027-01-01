import ActualOldNativeRawSiteOKUniformUnique432
import ActualOldAnyBasedMinUniformAngle432
import ActualOldActualFrameHInverseFromUniform432

/-! Any actual chosen based h/c compact-minimizing logarithms
inherit the uniform before-L Hessian cap on the historical
rawSiteOK event, hence their actual completed H is invertible.
The input is the literal global based cost and auxiliary min,
not arbitrary z or an independent determinant assumption. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.Operator
set_option maxHeartbeats 500000
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {n:ℕ}[NeZero n]
variable (U:Config n)(r:Site n)(lift:I→LiftVector)(ord:FrameOrder)(r0:I)(δF:ℝ)
local notation "Wt" => actualOrderedFrameTable r lift ord
local notation "Wb" => actualOldOrderedCompactBasedPair432 U Wt
theorem actualOldNativeBasedHCloseUniform432(z:FrameVec I)
    (hδ:0≤δF)(ρ:ℝ)(hερ:δF<ρ)(hzn:‖z‖<ρ)
    (hcap:∀A:ActualOldBasedMatrixBank432 I,∀z:FrameVec I,
      ‖A-actualOldBasedFlatBank432 (I:=I)‖<ρ→‖z‖<ρ→‖actualOldBasedJacobian432 A z-frameH0‖≤1/2)
    (hW:∀i j o,chord (Wb i j o)≤δF):
    ‖actualFrameJacobian U Wt 0 z-frameH0‖≤(1/2:ℝ)∧
    IsUnit (actualFrameJacobian U Wt 0 z).det∧‖(actualFrameJacobian U Wt 0 z)⁻¹‖≤2:=by
  have hA:=actualOldBasedPhysicalBankNorm432 U r lift ord δF hδ hW
  have hH:=hcap (fun x u o i j=>actualFramePairMatrix U Wt 0 x u o i j) z (hA.trans_lt hερ) hzn
  rw [actualOldBasedJacobianPhysical432] at hH
  exact ⟨hH,actualOldFrameH0CloseInverseNorm432 _ hH⟩
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeBasedHCloseUniform432
