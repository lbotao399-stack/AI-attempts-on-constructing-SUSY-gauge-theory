import ActualOldNativeRawPairRowBudget432
/-! Exact derivative pullback from the same original based objective
into the fixed two-endpoint pair. Coincident endpoints retain both roles. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldBasedMatrixBank432 I

def pairRestrictLeft432(x:I):Z→L[ℝ](Fin 3→ℝ):=
  ContinuousLinearMap.pi (fun c=>ContinuousLinearMap.proj (x,c))
def pairRestrict432(x u:I):Z→L[ℝ]PairFrame432:=
  (pairRestrictLeft432 x).prod (pairRestrictLeft432 u)

theorem pairRestrictRead432(x u:I)(z:Z):
    pairRestrict432 x u z=(fun a=>z (x,a),fun a=>z (u,a)):=rfl

theorem actualOldPairObjectiveRead432(A:F)(z:Z):
    actualOldBasedObjective432 A z=((Fintype.card I:ℝ)^2)⁻¹*
      ∑x:I,∑u:I,∑o:FrameOrder,(1/24:ℝ)*pairObjective432 (A x u o) (pairRestrict432 x u z):=by
  rfl

theorem pairObjectiveFixedBankDeriv432(A:PairBank432)(z:PairFrame432):
    HasFDerivAt (fun zz:PairFrame432=>pairObjective432 A zz) (pairGradient432 A z) z:=by
  rw [pairGradientJoint432]
  let P:PairFrame432→PairAll432:=fun z=>(A,z)
  have hP:HasFDerivAt P pairFrameEmbed432 z:=
    (hasFDerivAt_const A z).prodMk (hasFDerivAt_id z)
  have hd:=((pairObjectiveSmooth432).differentiable (by simp) (A,z)).hasFDerivAt
  exact hd.comp z hP
theorem pairGradientFixedBankDeriv432(A:PairBank432)(z:PairFrame432):
    HasFDerivAt (fun zz:PairFrame432=>pairGradient432 A zz) (pairHessian432 A z) z:=by
  rw [pairHessianJoint432]
  let P:PairFrame432→PairAll432:=fun z=>(A,z)
  have hP:HasFDerivAt P pairFrameEmbed432 z:=
    (hasFDerivAt_const A z).prodMk (hasFDerivAt_id z)
  have hd:=((pairGradientJointSmooth432).differentiable (by simp) (A,z)).hasFDerivAt
  exact hd.comp z hP

def pairObjectivePullback432(A:F)(x u:I)(o:FrameOrder)(z:Z):ℝ:=
  (1/24:ℝ)*pairObjective432 (A x u o) (pairRestrict432 x u z)
def pairGradientPullback432(A:F)(x u:I)(o:FrameOrder)(z:Z):Z→L[ℝ]ℝ:=
  (1/24:ℝ) • (pairGradient432 (A x u o) (pairRestrict432 x u z)).comp (pairRestrict432 x u)

theorem pairObjectivePullbackDeriv432(A:F)(x u:I)(o:FrameOrder)(z:Z):
    HasFDerivAt (pairObjectivePullback432 A x u o) (pairGradientPullback432 A x u o z) z:=by
  have hd:(HasFDerivAt (fun zz:PairFrame432=>pairObjective432 (A x u o) zz)
      (pairGradient432 (A x u o) (pairRestrict432 x u z)) (pairRestrict432 x u z)):=
    pairObjectiveFixedBankDeriv432 (A x u o) (pairRestrict432 x u z)
  have hc:=hd.comp z (pairRestrict432 x u).hasFDerivAt
  exact hc.const_mul (1/24:ℝ)

set_option maxHeartbeats 2000000 in
theorem actualOldBasedGradientPullback432(A:F)(z:Z):
    fderiv ℝ (fun zz:Z=>actualOldBasedObjective432 A zz) z=
    ((Fintype.card I:ℝ)^2)⁻¹ •
      ∑x:I,∑u:I,∑o:FrameOrder,pairGradientPullback432 A x u o z:=by
  have hd:HasFDerivAt (fun zz:Z=>∑x:I,∑u:I,∑o:FrameOrder,pairObjectivePullback432 A x u o zz)
      (∑x:I,∑u:I,∑o:FrameOrder,pairGradientPullback432 A x u o z) z:=by
    apply HasFDerivAt.fun_sum
    intro x _
    apply HasFDerivAt.fun_sum
    intro u _
    apply HasFDerivAt.fun_sum
    intro o _
    exact pairObjectivePullbackDeriv432 A x u o z
  have hh:=hd.const_mul ((Fintype.card I:ℝ)^2)⁻¹
  rw [show (fun zz:Z=>actualOldBasedObjective432 A zz)=(fun zz:Z=>((Fintype.card I:ℝ)^2)⁻¹*
    ∑x:I,∑u:I,∑o:FrameOrder,pairObjectivePullback432 A x u o zz) by funext zz; rfl]
  exact hh.fderiv
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedGradientPullback432

