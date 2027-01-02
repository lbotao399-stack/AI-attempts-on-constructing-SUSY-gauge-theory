import ActualOldNativeAnnularBasedVelocityCore432
import ActualOldActualFrameHInverseFromUniform432
/-! Weak velocity comparison in the fixed finite based pair bank. All
neighbourhoods and operator bounds are chosen before physical period;
flat direction may vary over the finite bank with known norm. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFrameCompletedProjector851
open scoped Matrix Matrix.Norms.Operator BigOperators
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option quotPrecheck false
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "F" => ActualOldBasedMatrixBank432 I
local notation "Z" => FrameVec I
local notation "E" => F×Z
local notation "A0" => actualOldBasedFlatBank432 (I:=I)
local notation "Ybank" => (fun az:E=>actualOldBasedFrameY432 az.1 az.2)

theorem actualOldBasedWeakOperatorRadius432(s:ℝ)(hs:0<s):
    ∃ρ:ℝ,0<ρ∧∀A:F,∀z:Z,‖A-A0‖<ρ→‖z‖<ρ→
      ‖actualOldBasedJacobian432 A z-frameH0‖≤s∧
      ‖fderiv ℝ Ybank (A,z)-fderiv ℝ Ybank (A0,0)‖≤s:=by
  have hH:ContinuousAt (fun az:E=>actualOldBasedJacobian432 az.1 az.2) (A0,0):=
    actualOldBasedJacobianContinuous432.continuousAt
  have hD0:ContDiff ℝ ⊤ (fun az:E=>fderiv ℝ Ybank az):=
    actualOldBasedFrameYSmooth432.fderiv_right (by simp)
  have hD:ContinuousAt (fun az:E=>fderiv ℝ Ybank az) (A0,0):=hD0.continuous.continuousAt
  obtain ⟨rH,hrH,hH⟩:=Metric.continuousAt_iff.mp hH s hs
  obtain ⟨rD,hrD,hD⟩:=Metric.continuousAt_iff.mp hD s hs
  refine ⟨min rH rD,lt_min hrH hrD,?_⟩
  intro A z hA hz
  have h:dist (A,z) (A0,0)<min rH rD:=by
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm,sub_zero,max_lt_iff]
    exact ⟨hA,hz⟩
  have h1:=hH (h.trans_le (min_le_left _ _))
  have h2:=hD (h.trans_le (min_le_right _ _))
  rw [dist_eq_norm,actualOldBasedFlatJacobianEqH0432] at h1
  rw [dist_eq_norm] at h2
  exact ⟨h1.le,h2.le⟩

theorem actualOldBasedSlopeWeakComparison432(A B B0:F)(z:Z)(s:ℝ)(hs:0≤s)
    (hD:‖fderiv ℝ Ybank (A,z)-fderiv ℝ Ybank (A0,0)‖≤s):
    ‖actualOldBasedInputSlope432 A B z-actualOldBasedInputSlope432 A0 B0 0‖≤
      s*‖B‖+‖fderiv ℝ Ybank (A0,0)‖*‖B-B0‖:=by
  let L:=fderiv ℝ Ybank (A,z)
  let L0:=fderiv ℝ Ybank (A0,0)
  have he:L (B,0)-L0 (B0,0)=(L-L0) (B,0)+L0 (B-B0,0):=by
    rw [ContinuousLinearMap.sub_apply,show ((B-B0,0):E)=(B,0)-(B0,0) by simp,map_sub]
    abel
  change ‖L (B,0)-L0 (B0,0)‖≤_
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((L-L0).le_opNorm (B,0)).trans (by
      rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  · exact (L0.le_opNorm (B-B0,0)).trans (by
      rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)])

theorem actualOldBasedVelocityWeakComparison432(A B B0:F)(z:Z)(s:ℝ)(hs:0≤s)(hs1:s≤1/2)
    (hH:‖actualOldBasedJacobian432 A z-frameH0‖≤s)
    (hD:‖fderiv ℝ Ybank (A,z)-fderiv ℝ Ybank (A0,0)‖≤s):
    ‖actualOldBasedVelocity432 A B z-actualOldBasedVelocity432 A0 B0 0‖≤
      2*(s*‖B‖+‖fderiv ℝ Ybank (A0,0)‖*‖B-B0‖)+2*s*‖fderiv ℝ Ybank (A0,0)‖*‖B0‖:=by
  let H:=actualOldBasedJacobian432 A z
  let C:=‖fderiv ℝ Ybank (A0,0)‖
  let v:=actualOldBasedInputSlope432 A B z
  let v0:=actualOldBasedInputSlope432 A0 B0 0
  have hU:IsUnit H.det:=actualOldFrameH0CloseIsUnit432 H (hH.trans hs1)
  have hW:=actualOldFrameVelocityPerturbation432 H hU s hs hs1 hH v v0
  have h0:(frameH0 (I:=I))⁻¹=frameH0Inverse:=by
    apply Matrix.inv_eq_right_inv
    exact frameH0RightInverse
  have hv0:‖v0‖≤C*‖B0‖:=by
    exact ((fderiv ℝ Ybank (A0,0)).le_opNorm (B0,0)).trans (by
      rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)])
  have hv:=actualOldBasedSlopeWeakComparison432 A B B0 z s hs hD
  unfold actualOldBasedVelocity432
  rw [actualOldBasedFlatJacobianEqH0432,h0]
  exact hW.trans (by
    have h1:=mul_le_mul_of_nonneg_left hv (by norm_num:0≤(2:ℝ))
    have h2:=mul_le_mul_of_nonneg_left hv0 (show 0≤2*s by positivity)
    dsimp [C] at h2
    nlinarith)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedWeakOperatorRadius432
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedVelocityWeakComparison432
