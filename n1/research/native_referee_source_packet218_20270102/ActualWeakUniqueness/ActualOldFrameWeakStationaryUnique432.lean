import ActualOldFrameInversePerturbation432
import ActualOldFrameJacobianGauge432
import ActualOldFrameYSmoothFromJoint432
import ActualOldFrameOrderedSmoothRead432
import Mathlib.Analysis.Calculus.MeanValue

/-! Actual literal completed stationarity Y is injective on
the genuine local convex weak chart when original actual
Jacobian differs from H0 by ≤1/2 in its row operator norm.
No stationary record choice is assumed unique. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators Matrix.Norms.Operator NNReal
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualOldFrameH0CLM432:FrameVec I→L[ℝ]FrameVec I:=
  ⟨Matrix.mulVecLin frameH0,LinearMap.continuous_of_finiteDimensional _⟩

variable {n:ℕ}[NeZero n]{J:Type}[Fintype J]
set_option maxHeartbeats 1000000 in
theorem actualOldFrameWeakStationaryUnique432(U:Config n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(s:Set (FrameVec I))(hs:Convex ℝ s)
    (hH:∀z∈s,‖actualFrameJacobian U W a z-frameH0‖≤(1/2:ℝ))
    (x y:FrameVec I)(hx:x∈s)(hy:y∈s)
    (hY:actualFrameY U W a x=actualFrameY U W a y):
    x=y:=by
  let F:=fun z=>actualFrameY U W a z
  let H:FrameVec I→L[ℝ]FrameVec I:=actualOldFrameH0CLM432
  let E:=fun z=>F z-H z
  have hd:∀z:FrameVec I,DifferentiableAt ℝ F z:=fun z=>actualOldFrameYFrameDiff432 U W a z
  have he:∀z∈s,DifferentiableAt ℝ E z:=fun z _=>(hd z).sub H.differentiableAt
  have hb:∀z∈s,‖fderiv ℝ E z‖≤(1/2:ℝ):=by
    intro z hz
    have hf:fderiv ℝ E z=fderiv ℝ F z-H:=
      ((hd z).hasFDerivAt.sub H.hasFDerivAt).fderiv
    rw [hf]
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    rw [ContinuousLinearMap.sub_apply]
    change ‖fderiv ℝ F z v-frameH0 *ᵥ v‖≤_
    rw [←actualOldFrameJacobianAction432,←Matrix.sub_mulVec]
    exact (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right (hH z hz) (norm_nonneg _))
  have hL:=Convex.norm_image_sub_le_of_norm_fderiv_le he hb hs hx hy
  have hE:E y-E x= -(frameH0 *ᵥ (y-x)):=by
    change (F y-frameH0 *ᵥ y)-(F x-frameH0 *ᵥ x)=_
    change F x=F y at hY
    rw [←hY,Matrix.mulVec_sub]
    abel
  rw [hE,norm_neg] at hL
  have hz:‖y-x‖≤‖frameH0 *ᵥ (y-x)‖:=by
    have heq:(frameH0Inverse (I:=I)) *ᵥ (frameH0 *ᵥ (y-x))=y-x:=by
      rw [Matrix.mulVec_mulVec,frameH0LeftInverse,Matrix.one_mulVec]
    calc
      _=‖frameH0Inverse *ᵥ (frameH0 *ᵥ (y-x))‖:=by rw [heq]
      _≤‖(frameH0Inverse (I:=I))‖*‖frameH0 *ᵥ (y-x)‖:=Matrix.linfty_opNorm_mulVec _ _
      _=_:=by rw [actualOldFrameH0InverseNorm432,one_mul]
  have hv:‖y-x‖=0:=by linarith [norm_nonneg (y-x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hv)).symm
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFrameWeakStationaryUnique432
