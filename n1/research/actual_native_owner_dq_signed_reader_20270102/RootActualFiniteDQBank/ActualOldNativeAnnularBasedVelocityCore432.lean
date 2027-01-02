import ActualOldNativeRawQLocalComplete432
import ActualOldActualFrameHInverseFromUniform432
/-! The actual original frame velocity depends only on the finite bank of
based pair matrix values and their literal directional derivatives. The
bank type is determined by I, not the physical period. This removes the
full ambient lattice from subsequent weak-continuity argument. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Matrix.Norms.Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "F" => ActualOldBasedMatrixBank432 I
local notation "Z" => FrameVec I
local notation "E" => F×Z

def actualOldBasedInputSlope432(A B:F)(z:Z):Z:=
  fderiv ℝ (fun az:E=>actualOldBasedFrameY432 az.1 az.2) (A,z) (B,0)

theorem actualOldBasedInputSlopeContinuous432:
    Continuous (fun p:(F×Z)×F=>actualOldBasedInputSlope432 p.1.1 p.2 p.1.2):=by
  let P:=fun p:E×F=>p.1
  let R:=fun p:E×F=>(p.2,(0:Z))
  have hP:Continuous P:=continuous_fst
  have hR:Continuous R:=continuous_snd.prodMk continuous_const
  have hC0:ContDiff ℝ ⊤ (fun e:E=>fderiv ℝ (fun az:E=>actualOldBasedFrameY432 az.1 az.2) e):=
    actualOldBasedFrameYSmooth432.fderiv_right (by simp)
  have hC:Continuous (fun e:E=>fderiv ℝ (fun az:E=>actualOldBasedFrameY432 az.1 az.2) e):=
    hC0.continuous
  exact (hC.comp hP).clm_apply hR

def actualOldBasedVelocity432(A B:F)(z:Z):Z:=
  -((actualOldBasedJacobian432 A z)⁻¹ *ᵥ actualOldBasedInputSlope432 A B z)

local notation "A0"=>actualOldBasedFlatBank432 (I:=I)
local notation "Ybank"=>(fun az:E=>actualOldBasedFrameY432 az.1 az.2)
local notation "C0"=>‖fderiv ℝ Ybank (A0,0)‖
theorem actualOldBasedFlatVelocityNorm432(B:F):
    ‖actualOldBasedVelocity432 A0 B 0‖≤C0*‖B‖:=by
  have hv0:(frameH0 (I:=I))⁻¹=frameH0Inverse:=Matrix.inv_eq_right_inv frameH0RightInverse
  unfold actualOldBasedVelocity432 actualOldBasedInputSlope432
  rw [actualOldBasedFlatJacobianEqH0432,hv0,norm_neg]
  apply (Matrix.linfty_opNorm_mulVec _ _).trans
  rw [actualOldFrameH0InverseNorm432,one_mul]
  have h:‖(fderiv ℝ Ybank (A0,0)) (B,0)‖≤C0*‖(B,(0:Z))‖:=
    (fderiv ℝ Ybank (A0,0)).le_opNorm _
  simpa [Prod.norm_def] using h

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedFlatVelocityNorm432
