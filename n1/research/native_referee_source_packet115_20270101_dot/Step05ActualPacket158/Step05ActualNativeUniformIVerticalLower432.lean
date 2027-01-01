import ActualOldNativeRawUniformHessian432
import ActualOldNativeJointBasedFrameIFT432
import ActualOldFiniteDQBankWeakCompletion432

/-! The actual completed frame Jacobian vertical derivative has a
uniform lower bound before I/L. Same original flat H0 inverse
sup norm one, actual weak Hessian radius ≤1/2, no new spectral
assumption. This is the exact actual H receiver for all implicit jets. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator ContDiff
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z"=>FrameVec I
local notation "B"=>ActualOldBasedMatrixBank432 I
local notation "X"=>B×Z

theorem rawTopNativeActualVerticalJacobianAction432(A:B)(z v:Z):
    fderiv ℝ (fun az:X=>actualOldBasedFrameY432 az.1 az.2) (A,z) (0,v)=actualOldBasedJacobian432 A z *ᵥ v:=by
  let Y:=fun az:X=>actualOldBasedFrameY432 az.1 az.2
  let R:Z→L[ℝ]X:=ContinuousLinearMap.inr ℝ B Z
  have hR:HasFDerivAt (fun v:Z=>Y (A,v)) ((fderiv ℝ Y (A,z)).comp R) z:=by
    have hp:HasFDerivAt (fun v:Z=>(A,v)) R z:=(hasFDerivAt_const A z).prodMk (hasFDerivAt_id z)
    exact (actualOldBasedFrameYSmooth432.differentiable (by simp) (A,z)).hasFDerivAt.comp z hp
  have hh:=congrArg (fun D:Z→L[ℝ]Z=>D v) hR.fderiv
  exact hh.symm.trans (actualOldNativeBasedJacobianAction432 A z v)

theorem rawTopNativeActualVerticalLowerFromClose432(A:B)(z v:Z)
    (hClose:‖actualOldBasedJacobian432 A z-frameH0‖≤(1/2:ℝ)):
    ‖v‖≤2*‖fderiv ℝ (fun az:X=>actualOldBasedFrameY432 az.1 az.2) (A,z) (0,v)‖:=by
  rw [rawTopNativeActualVerticalJacobianAction432]
  let H:=actualOldBasedJacobian432 A z
  have hv:v=frameH0Inverse *ᵥ (frameH0 *ᵥ v):=by
    rw [Matrix.mulVec_mulVec,frameH0LeftInverse,Matrix.one_mulVec]
  have h0:‖v‖≤‖frameH0 *ᵥ v‖:=by
    conv_lhs=>rw [hv]
    exact (Matrix.linfty_opNorm_mulVec _ _).trans_eq (by rw [actualOldFrameH0InverseNorm432,one_mul])
  have he:frameH0 *ᵥ v=H*ᵥv-(H-frameH0)*ᵥv:=by
    rw [Matrix.sub_mulVec]
    abel
  rw [he] at h0
  have h1:=norm_sub_le (H*ᵥv) ((H-frameH0)*ᵥv)
  have h2:= (Matrix.linfty_opNorm_mulVec (H-frameH0) v).trans
    (mul_le_mul_of_nonneg_right hClose (norm_nonneg _))
  linarith

theorem rawTopNativeActualVerticalUniformLower432:
    ∃r:ℝ,0<r∧∀(I:Type)[Fintype I][Nonempty I][DecidableEq I],
      ∀(A:ActualOldBasedMatrixBank432 I)(z v:FrameVec I),
      ‖A-actualOldBasedFlatBank432‖<r→‖z‖<r→
      ‖v‖≤2*‖fderiv ℝ (fun az:ActualOldBasedMatrixBank432 I×FrameVec I=>actualOldBasedFrameY432 az.1 az.2) (A,z) (0,v)‖:=by
  obtain ⟨r,hr,hH⟩:=actualOldNativeBasedUniformThreshold432
  exact ⟨r,hr,fun I _ _ _ A z v hA hz=>rawTopNativeActualVerticalLowerFromClose432 A z v (hH I A z hA hz)⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualVerticalUniformLower432
