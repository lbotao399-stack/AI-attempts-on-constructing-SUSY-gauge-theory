import ActualOldNativeRawPairGradientRead432
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldBasedMatrixBank432 I

theorem actualOldBasedGradientRowPullback432(A:F)(z:Z)(i:FrameSlot I):
    actualOldBasedFrameGradient432 A z i=
    ((Fintype.card I:ℝ)^2)⁻¹*
      ∑x:I,∑u:I,∑o:FrameOrder,(1/24:ℝ)*
        (pairGradient432 (A x u o) (pairRestrict432 x u z))
          (pairRestrict432 x u (Pi.single i 1)):=by
  unfold actualOldBasedFrameGradient432
  rw [actualOldBasedGradientPullback432]
  simp [pairGradientPullback432]

def pairHessianRowPullback432(A:F)(x u:I)(o:FrameOrder)(z:Z)(i:FrameSlot I):Z→L[ℝ]ℝ:=
  (1/24:ℝ) •
    ((ContinuousLinearMap.apply ℝ ℝ (pairRestrict432 x u (Pi.single i 1))).comp
      ((pairHessian432 (A x u o) (pairRestrict432 x u z)).comp (pairRestrict432 x u)))

theorem pairGradientRowPullbackDeriv432(A:F)(x u:I)(o:FrameOrder)(z:Z)(i:FrameSlot I):
    HasFDerivAt (fun zz:Z=>(1/24:ℝ)*
      pairGradient432 (A x u o) (pairRestrict432 x u zz) (pairRestrict432 x u (Pi.single i 1)))
      (pairHessianRowPullback432 A x u o z i) z:=by
  have hd:HasFDerivAt (fun zz:PairFrame432=>pairGradient432 (A x u o) zz)
      (pairHessian432 (A x u o) (pairRestrict432 x u z)) (pairRestrict432 x u z):=
    pairGradientFixedBankDeriv432 (A x u o) (pairRestrict432 x u z)
  have hc:=hd.comp z (pairRestrict432 x u).hasFDerivAt
  have he:=(ContinuousLinearMap.apply ℝ ℝ (pairRestrict432 x u (Pi.single i 1))).hasFDerivAt.comp z hc
  exact he.const_mul (1/24:ℝ)

set_option maxHeartbeats 2000000 in
theorem actualOldBasedGradientRowDeriv432(A:F)(z:Z)(i:FrameSlot I):
    HasFDerivAt (fun zz:Z=>actualOldBasedFrameGradient432 A zz i)
      (((Fintype.card I:ℝ)^2)⁻¹ •∑x:I,∑u:I,∑o:FrameOrder,pairHessianRowPullback432 A x u o z i) z:=by
  have hd:HasFDerivAt (fun zz:Z=>∑x:I,∑u:I,∑o:FrameOrder,(1/24:ℝ)*
      pairGradient432 (A x u o) (pairRestrict432 x u zz) (pairRestrict432 x u (Pi.single i 1)))
      (∑x:I,∑u:I,∑o:FrameOrder,pairHessianRowPullback432 A x u o z i) z:=by
    apply HasFDerivAt.fun_sum; intro x _
    apply HasFDerivAt.fun_sum; intro u _
    apply HasFDerivAt.fun_sum; intro o _
    exact pairGradientRowPullbackDeriv432 A x u o z i
  have hh:=hd.const_mul ((Fintype.card I:ℝ)^2)⁻¹
  rw [show (fun zz:Z=>actualOldBasedFrameGradient432 A zz i)=_
    by funext zz; exact actualOldBasedGradientRowPullback432 A zz i]
  exact hh
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedGradientRowDeriv432

