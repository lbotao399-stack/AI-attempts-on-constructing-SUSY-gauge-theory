import ActualOldNativeRawPairHessianRead432
import ActualOldNativeRawFrameProjectionBudget432
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldBasedMatrixBank432 I
def actualOldFrameMatrixMap432(M:Matrix (FrameSlot I) (FrameSlot I) ℝ):Z→L[ℝ]Z:=
  ContinuousLinearMap.pi (fun i=>∑j:FrameSlot I,M i j • ContinuousLinearMap.proj j)
theorem actualOldFrameMatrixMapRead432(M:Matrix (FrameSlot I) (FrameSlot I) ℝ)(z:Z):
    actualOldFrameMatrixMap432 M z=M*ᵥz:=by
  funext i
  simp [actualOldFrameMatrixMap432,Matrix.mulVec,dotProduct]

theorem actualOldFrameCLMRead432(D:Z→L[ℝ]ℝ)(v:Z):
    D v=∑j:FrameSlot I,v j * D (Pi.single j 1):=by
  have hv:v=∑j:FrameSlot I,v j • Pi.single j (1:ℝ):=by
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite]
  conv_lhs => rw [hv]
  simp

theorem actualOldFrameMatrixMapSingle432(M:Matrix (FrameSlot I) (FrameSlot I) ℝ)(j:FrameSlot I):
    actualOldFrameMatrixMap432 M (Pi.single j 1)=fun i=>M i j:=by
  rw [actualOldFrameMatrixMapRead432]
  funext i
  simp [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]

set_option maxHeartbeats 2000000 in
theorem actualOldCompletedHessianRead432(A:F)(z:Z):
    actualOldBasedJacobian432 A z=
      frameP*((Fintype.card I:ℝ) • actualOldBasedObjectiveHessian432 A (frameP*ᵥz))*frameP+(1-frameP):=by
  let P:Matrix (FrameSlot I) (FrameSlot I) ℝ:=frameP
  let Pmap:=actualOldFrameMatrixMap432 P
  let C:=actualOldFrameMatrixMap432 (1-P)
  let G:=fun zz:Z=>actualOldBasedFrameGradient432 A zz
  let H:=fun i:FrameSlot I=>fderiv ℝ (fun zz:Z=>G zz i) (Pmap z)
  have hG(i:FrameSlot I):HasFDerivAt (fun zz:Z=>G zz i) (H i) (Pmap z):=
    (actualOldBasedGradientRowDeriv432 A (Pmap z) i).differentiableAt.hasFDerivAt
  have hPmap:HasFDerivAt Pmap Pmap z:=Pmap.hasFDerivAt
  have hcomp(i:FrameSlot I):HasFDerivAt (fun zz:Z=>G (Pmap zz) i) ((H i).comp Pmap) z:=
    (hG i).comp z hPmap
  have hrow(i:FrameSlot I):HasFDerivAt (fun zz:Z=>actualOldBasedFrameY432 A zz i)
    ((Fintype.card I:ℝ) • ∑k:FrameSlot I,P i k • (H k).comp Pmap+
      (ContinuousLinearMap.proj i).comp C) z:=by
    have hs:HasFDerivAt (fun zz:Z=>∑k:FrameSlot I,P i k*G (Pmap zz) k)
      (∑k:FrameSlot I,P i k • (H k).comp Pmap) z:=by
      apply HasFDerivAt.fun_sum
      intro k _
      exact (hcomp k).const_mul (P i k)
    have hc:=(ContinuousLinearMap.proj i).hasFDerivAt.comp z C.hasFDerivAt
    have hh:=(hs.const_mul (Fintype.card I:ℝ)).add hc
    have he:(fun zz:Z=>actualOldBasedFrameY432 A zz i)=
      (fun zz:Z=>(Fintype.card I:ℝ)*∑k:FrameSlot I,P i k*G (Pmap zz) k + C zz i):=by
      funext zz
      simp [actualOldBasedFrameY432,P,Pmap,C,G,actualOldFrameMatrixMapRead432,Matrix.mulVec,dotProduct]
    rw [he]
    exact hh
  ext i j
  unfold actualOldBasedJacobian432
  have hh:=(hrow i).fderiv
  have hD:HasFDerivAt (fun zz=>actualOldBasedFrameY432 A zz)
      (ContinuousLinearMap.pi (fun i=>((Fintype.card I:ℝ) • ∑k:FrameSlot I,P i k • (H k).comp Pmap+
      (ContinuousLinearMap.proj i).comp C))) z:=hasFDerivAt_pi.mpr hrow
  rw [hD.fderiv]
  simp only [ContinuousLinearMap.pi_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
  rw [actualOldFrameMatrixMapSingle432,actualOldFrameMatrixMapSingle432]
  have hH(k:FrameSlot I):H k (fun i=>P i j)=∑l:FrameSlot I,P l j*H k (Pi.single l 1):=
    actualOldFrameCLMRead432 _ _
  simp_rw [hH]
  simp [H,G,Pmap,C,P,actualOldFrameMatrixMapRead432,actualOldBasedObjectiveHessian432,Matrix.mul_apply,Matrix.smul_apply,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompletedHessianRead432
