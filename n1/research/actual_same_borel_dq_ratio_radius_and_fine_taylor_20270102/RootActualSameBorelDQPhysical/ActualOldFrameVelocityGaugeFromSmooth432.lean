import ActualOldFrameOrderedSmoothRead432
import ActualOldFrameVelocityGauge432
import ActualOldFrameGradientJointSmooth432

/-! Actual fixed-U finite objective and Y smoothness discharge
local derivative/germ covariance of the native actual implicit
velocity. Only actual geometric ordered table and invertibility. -/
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

set_option maxHeartbeats 3000000 in
theorem actualOldOriginalFrameVelocityGaugeFromSmooth432
    (g:Site N.val→SU2)(U:Config N.val)(r:Site N.val)(lift:I→LiftVector)(σ:FrameOrder)
    (z:FrameVec I)(b:ActualFrameInput N.val)
    (hH:IsUnit (actualFrameJacobian U (actualOrderedFrameTable r lift σ) 0 z).det)
    (hH':IsUnit (actualFrameJacobian (actualOldJetGaugeField432 g U) (actualOrderedFrameTable r lift σ) 0
      (actualOldFrameLogGauge432 (g r) z)).det):
    actualFirstReferenceFrameVelocity432 N (actualOldJetGaugeField432 g U) (actualOrderedFrameTable r lift σ)
      (actualOldFrameLogGauge432 (g r) z) (actualOldFrameInputGauge432 g b)=
      actualOldFrameLogGauge432 (g r) (actualFirstReferenceFrameVelocity432 N U (actualOrderedFrameTable r lift σ) z b):=by
  let W:=actualOrderedFrameTable r lift σ
  let U':=actualOldJetGaugeField432 g U
  have hz:actualOldFrameInputGauge432 g (0:ActualFrameInput N.val)=0:=by
    funext p
    simp [actualOldFrameInputGauge432,actualOldRootColorRotate432]
  have he:∀(a:ActualFrameInput N.val)(z:FrameVec I),
      actualFrameY U' W (actualOldFrameInputGauge432 g a) (actualOldFrameLogGauge432 (g r) z)=
        actualOldFrameLogGauge432 (g r) (actualFrameY U W a z):=
    fun a z=>actualOldOriginalFrameYGauge432 g U a W z
      (fun i=>actualOrderedRouteEndpoint r σ (lift i))
      (fun i j o=>actualOrderedRelativeEndpoint r o (lift i) (lift j)) (actualOldFrameObjectiveFrameDiff432 U' W _ _)
  have hd:=actualOldFrameYFrameDiff432 U W 0 z
  have hd':=actualOldFrameYFrameDiff432 U' W (actualOldFrameInputGauge432 g 0)
    (actualOldFrameLogGauge432 (g r) z)
  have he0:∀ᶠ z' in nhds z,actualFrameY U' W (actualOldFrameInputGauge432 g 0)
      (actualOldFrameLogGauge432 (g r) z')=
      actualOldFrameLogGauge432 (g r) (actualFrameY U W 0 z'):=Filter.Eventually.of_forall (he 0)
  have hl:∀ᶠ t in nhds (0:ℝ),actualFrameY U' W (t • actualOldFrameInputGauge432 g b)
      (actualOldFrameLogGauge432 (g r) z)=
      actualOldFrameLogGauge432 (g r) (actualFrameY U W (t • b) z):=by
    apply Filter.Eventually.of_forall
    intro t
    rw [←actualOldFrameInputGaugeSmul432]
    exact he (t • b) z
  exact actualOldOriginalFrameVelocityGauge432 N g U W z b (fun p=>congrFun hz p)
    hd hd' he0 (actualOldFrameYInputLineDeriv432 U W b z) hl hH hH'

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOriginalFrameVelocityGaugeFromSmooth432
