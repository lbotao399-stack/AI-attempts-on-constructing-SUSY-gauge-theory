import ActualOldFrameInversePerturbation432

/-! Actual completed frame H0 invertibility gives actual physical
weak Hessian unit from its true strict row-norm comparison.
No independent hH required in the local amplitude estimate. -/
namespace XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators Matrix.Norms.Operator NNReal
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Mat"=>Matrix (FrameSlot I) (FrameSlot I) ℝ

theorem actualOldFrameSmallHessianUnit432(H:Mat)
    (hclose:‖H-frameH0‖≤(1/2:ℝ)):IsUnit H.det:=by
  apply (Matrix.isUnit_iff_isUnit_det H).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w hw
  have he:H *ᵥ (v-w)=0:=by rw [Matrix.mulVec_sub,hw,sub_self]
  let z:=v-w
  have hz:(frameH0Inverse (I:=I):Mat) *ᵥ ((H-frameH0) *ᵥ z)= -z:=by
    dsimp [z]
    rw [Matrix.sub_mulVec,he,zero_sub,Matrix.mulVec_neg,Matrix.mulVec_mulVec,
      frameH0LeftInverse,Matrix.one_mulVec]
  have hnorm:‖z‖≤(1/2:ℝ)*‖z‖:=by
    calc
      ‖z‖=‖(frameH0Inverse (I:=I):Mat) *ᵥ ((H-frameH0) *ᵥ z)‖:=by rw [hz,norm_neg]
      _≤‖(frameH0Inverse (I:=I):Mat)‖*‖(H-frameH0) *ᵥ z‖:=Matrix.linfty_opNorm_mulVec _ _
      _=‖(H-frameH0) *ᵥ z‖:=by rw [actualOldFrameH0InverseNorm432,one_mul]
      _≤‖H-frameH0‖*‖z‖:=Matrix.linfty_opNorm_mulVec _ _
      _≤(1/2:ℝ)*‖z‖:=mul_le_mul_of_nonneg_right hclose (norm_nonneg _)
  have hz0:‖z‖=0:=by linarith [norm_nonneg z]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz0)

theorem actualOldFrameInversePerturbationFromSmall432(H:Mat)(δ:ℝ)
    (hδ:0≤δ)(hδ1:δ≤1/2)(hclose:‖H-frameH0‖≤δ):
    ‖H⁻¹‖≤2 ∧ ‖H⁻¹-frameH0Inverse‖≤2*δ:=
  actualOldFrameInversePerturbation432 H
    (actualOldFrameSmallHessianUnit432 H (hclose.trans hδ1)) δ hδ hδ1 hclose
end
end XuGap.ActualFrameCompletedProjector851
#print axioms XuGap.ActualFrameCompletedProjector851.actualOldFrameSmallHessianUnit432
