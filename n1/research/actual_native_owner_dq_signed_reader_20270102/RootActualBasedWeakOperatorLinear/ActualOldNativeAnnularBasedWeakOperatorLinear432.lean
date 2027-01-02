import ActualOldNativeAnnularFixedLocalLipschitz432
import ActualOldNativeRawQLocalComplete432
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFrameCompletedProjector851
open scoped Matrix Matrix.Norms.Operator BigOperators
noncomputable section
set_option quotPrecheck false
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "F"=>ActualOldBasedMatrixBank432 I
local notation "Z"=>FrameVec I
local notation "E"=>F×Z
local notation "A0"=>actualOldBasedFlatBank432 (I:=I)
local notation "Ybank"=>(fun az:E=>actualOldBasedFrameY432 az.1 az.2)
/-- The actual original frame Jacobian is the matrix representation
of the true restricted ambient derivative. Thus the actual fixed bank
C² supplies a linear, not merely epsilon-delta, weak Hessian bound. -/
theorem actualOldNativeBasedJacobianRestriction432(A:F)(z:Z):
    actualOldBasedJacobian432 A z=
      LinearMap.toMatrix' ((fderiv ℝ Ybank (A,z)).comp
        ((0:Z→L[ℝ] F).prod (ContinuousLinearMap.id ℝ Z))).toLinearMap:=by
  ext i j
  rw [actualOldBasedJacobianJointRead432]
  simp [LinearMap.toMatrix'_apply,ContinuousLinearMap.comp_apply]
theorem actualOldNativeBasedWeakOperatorLinear432:
    ∃r C:ℝ,0<r∧0≤C∧∀A:F,∀z:Z,
      ‖(A,z)-(A0,0)‖<r→
      ‖actualOldBasedJacobian432 A z-frameH0‖≤C*‖(A,z)-(A0,0)‖∧
      ‖fderiv ℝ Ybank (A,z)-fderiv ℝ Ybank (A0,0)‖≤C*‖(A,z)-(A0,0)‖:=by
  have hY:ContDiff ℝ ⊤ Ybank:=actualOldBasedFrameYSmooth432
  have hD:ContDiff ℝ 1 (fun az:E=>fderiv ℝ Ybank az):=hY.fderiv_right (by simp)
  obtain ⟨r,C,hr,hC,hLip⟩:=actualOldNativeFixedLocalLipschitz432
    (fun az:E=>fderiv ℝ Ybank az) (A0,0) hD.contDiffAt
  refine ⟨r,C,hr,hC,?_⟩
  intro A z hz
  have h:=hLip (A,z) hz
  refine ⟨?_,h⟩
  let R:Z→L[ℝ]E:=(0:Z→L[ℝ]F).prod (ContinuousLinearMap.id ℝ Z)
  have hR:‖R‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    change ‖((0:F),v)‖≤1*‖v‖
    simp [Prod.norm_def,norm_nonneg v]
  rw [←actualOldBasedFlatJacobianEqH0432,
    actualOldNativeBasedJacobianRestriction432,actualOldNativeBasedJacobianRestriction432]
  have he:LinearMap.toMatrix' (((fderiv ℝ Ybank (A,z)).comp R).toLinearMap)-
    LinearMap.toMatrix' (((fderiv ℝ Ybank (A0,0)).comp R).toLinearMap)=
    LinearMap.toMatrix' (((fderiv ℝ Ybank (A,z)-fderiv ℝ Ybank (A0,0)).comp R).toLinearMap):=by
    ext i j
    simp [LinearMap.toMatrix'_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply]
  rw [he,Matrix.linfty_opNorm_toMatrix]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact ((mul_le_mul_of_nonneg_left hR (norm_nonneg _)).trans_eq (mul_one _)).trans h
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeBasedJacobianRestriction432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeBasedWeakOperatorLinear432
