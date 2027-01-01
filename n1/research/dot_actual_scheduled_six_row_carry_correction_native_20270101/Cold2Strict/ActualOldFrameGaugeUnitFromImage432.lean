import ActualOldFrameGaugeNonsingular432

/-! Genuine weak gauge H may be close to H0 although original
gauge coordinates are not. Transfer actual nonsingularity back
using exact conjugation and invertible root color action. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

set_option maxHeartbeats 1000000 in
theorem actualOldOriginalFrameGaugeUnitFromImage432
    (g:Site N.val→SU2)(U:Config N.val)(r:Site N.val)(lift:I→LiftVector)(σ:FrameOrder)(z:FrameVec I)
    (hH':IsUnit (actualFrameJacobian (actualOldJetGaugeField432 g U) (actualOrderedFrameTable r lift σ) 0
      (actualOldFrameLogGauge432 (g r) z)).det):
    IsUnit (actualFrameJacobian U (actualOrderedFrameTable r lift σ) 0 z).det:=by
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
  apply (Matrix.isUnit_iff_isUnit_det H).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  have hi:Function.Injective (fun v:FrameVec I=>H' *ᵥ v):=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det H').mpr hH')
  have hR:R x=R y:=hi (by change H' *ᵥ R x=H' *ᵥ R y; rw [hh,hh,hxy])
  have h:=congrArg (actualOldFrameLogGauge432 (I:=I) (g r)⁻¹) hR
  dsimp only [R] at h
  have hx:actualOldFrameLogGauge432 (g r)⁻¹ (actualOldFrameLogGauge432 (g r) x)=x:=by
    simpa only [inv_inv] using actualOldFrameLogGaugeInverse432 ((g r)⁻¹) x
  have hy:actualOldFrameLogGauge432 (g r)⁻¹ (actualOldFrameLogGauge432 (g r) y)=y:=by
    simpa only [inv_inv] using actualOldFrameLogGaugeInverse432 ((g r)⁻¹) y
  rwa [hx,hy] at h
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOriginalFrameGaugeUnitFromImage432
