import ActualOldNativeRawPairRowBudget432
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
theorem actualOldNativeFrameMeanNorm432:
    ‖frameMeanMatrix (I:=I)‖≤1:=by
  rw [Matrix.linfty_opNorm_def]
  norm_num
  intro a b
  rw [←NNReal.coe_le_coe,NNReal.coe_sum]
  let i:FrameSlot I:=(a,b)
  change (∑j:FrameSlot I,|frameMeanMatrix i j|)≤1
  have hnonneg:∀j:FrameSlot I,0≤frameMeanMatrix i j:=by
    intro j;unfold frameMeanMatrix;split <;> positivity
  simp_rw [abs_of_nonneg (hnonneg _)]
  exact (frameMeanRow i).le
theorem actualOldNativeFramePNorm432:
    ‖frameP (I:=I)‖≤2:=by
  rw [frameP_eq]
  have hh:=norm_sub_le (1:Matrix (FrameSlot I) (FrameSlot I) ℝ) frameMeanMatrix
  rw [norm_one] at hh
  exact hh.trans (by linarith [actualOldNativeFrameMeanNorm432 (I:=I)])

theorem actualOldNativeFrameProjectionBudget432
    (H:I→I→FrameOrder→PairRole432→PairRole432→ℝ)
    (η:ℝ)(hη:0≤η)(hH:∀x u o p q,|H x u o p q|≤η):
    ‖frameP*((Fintype.card I:ℝ) • pairSumHessian432 H)*frameP‖≤288*η:=by
  have hP:=actualOldNativeFramePNorm432 (I:=I)
  have hS:=pairPullbackHessianNormBudget432 H η hη hH
  have h1:=Matrix.linfty_opNorm_mul (frameP (I:=I)) ((Fintype.card I:ℝ) • pairSumHessian432 H)
  have h2:=Matrix.linfty_opNorm_mul (frameP*((Fintype.card I:ℝ) • pairSumHessian432 H)) frameP
  exact h2.trans ((mul_le_mul_of_nonneg_right
    (h1.trans (mul_le_mul hP hS (norm_nonneg _) (by norm_num))) (norm_nonneg _)).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hP (show 0≤2*(72*η) by positivity)]))
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeFrameProjectionBudget432
