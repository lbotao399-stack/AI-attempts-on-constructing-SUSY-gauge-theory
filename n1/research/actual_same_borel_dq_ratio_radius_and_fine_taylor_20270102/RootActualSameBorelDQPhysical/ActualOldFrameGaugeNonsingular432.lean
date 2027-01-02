import ActualOldFrameVelocityGaugeFromSmooth432

/-! Transformed actual completed Hessian nonsingularity follows
from actual original branch nonsingularity and exact gauge
conjugation, not independent fit or extra derivative receipt. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

set_option maxHeartbeats 1000000 in
theorem actualOldOriginalFrameGaugeNonsingular432
    (g:Site N.val→SU2)(U:Config N.val)(r:Site N.val)(lift:I→LiftVector)(σ:FrameOrder)(z:FrameVec I)
    (hH:IsUnit (actualFrameJacobian U (actualOrderedFrameTable r lift σ) 0 z).det):
    IsUnit (actualFrameJacobian (actualOldJetGaugeField432 g U) (actualOrderedFrameTable r lift σ) 0
      (actualOldFrameLogGauge432 (g r) z)).det:=by
  let W:=actualOrderedFrameTable r lift σ
  let U':=actualOldJetGaugeField432 g U
  let R:=actualOldFrameLogGauge432 (I:=I) (g r)
  let H:=actualFrameJacobian U W 0 z
  let H':=actualFrameJacobian U' W 0 (R z)
  have hz:actualOldFrameInputGauge432 g (0:ActualFrameInput N.val)=0:=by
    funext p
    simp [actualOldFrameInputGauge432,actualOldRootColorRotate432]
  have he:∀z':FrameVec I,actualFrameY U' W (actualOldFrameInputGauge432 g 0) (R z')=R (actualFrameY U W 0 z'):=by
    intro z'
    exact actualOldOriginalFrameYGauge432 g U 0 W z'
      (fun i=>actualOrderedRouteEndpoint r σ (lift i))
      (fun i j o=>actualOrderedRelativeEndpoint r o (lift i) (lift j))
      (actualOldFrameObjectiveFrameDiff432 U' W _ _)
  have hh:∀v:FrameVec I,H' *ᵥ R v=R (H *ᵥ v):=by
    intro v
    have hp:=actualOldFrameJacobianGauge432 g U 0 W z v
      (actualOldFrameYFrameDiff432 U W 0 z)
      (actualOldFrameYFrameDiff432 U' W (actualOldFrameInputGauge432 g 0) (R z))
      (Filter.Eventually.of_forall he)
    rw [hz] at hp
    exact hp
  apply (Matrix.isUnit_iff_isUnit_det H').mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro y
  let v:=H⁻¹ *ᵥ actualOldFrameLogGauge432 (g r)⁻¹ y
  refine ⟨R v,?_⟩
  rw [hh]
  dsimp [v,R]
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv H hH,Matrix.one_mulVec,
    actualOldFrameLogGaugeInverse432]

theorem actualOldOriginalFrameVelocityGaugeFromOneUnit432
    (g:Site N.val→SU2)(U:Config N.val)(r:Site N.val)(lift:I→LiftVector)(σ:FrameOrder)
    (z:FrameVec I)(b:ActualFrameInput N.val)
    (hH:IsUnit (actualFrameJacobian U (actualOrderedFrameTable r lift σ) 0 z).det):
    actualFirstReferenceFrameVelocity432 N (actualOldJetGaugeField432 g U) (actualOrderedFrameTable r lift σ)
      (actualOldFrameLogGauge432 (g r) z) (actualOldFrameInputGauge432 g b)=
      actualOldFrameLogGauge432 (g r) (actualFirstReferenceFrameVelocity432 N U (actualOrderedFrameTable r lift σ) z b):=
  actualOldOriginalFrameVelocityGaugeFromSmooth432 N g U r lift σ z b hH
    (actualOldOriginalFrameGaugeNonsingular432 N g U r lift σ z hH)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOriginalFrameVelocityGaugeFromOneUnit432
