import ActualOldFrameJacobianGauge432
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Exact same actual implicit velocity formula from original
ActualFirstProtectedReferenceDQ432. Gauge covariance of true
local derivative chain and positive actual Jacobian determinant;
not a replacement H inverse or independently fitted branch. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators
noncomputable section
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

def actualFirstReferenceFrameVelocity432
    (Ubar:Config N.val)(W:ActualFramePairRoutes N.val I J)
    (z:FrameVec I)(b:ActualFrameInput N.val):FrameVec I:=
  let H:=actualFrameJacobian Ubar W 0 z;
  -(H⁻¹ *ᵥ (fderiv ℝ (fun t:ℝ=>actualFrameY Ubar W (t • b) z) 0 1))

theorem actualOldOriginalFrameVelocityGauge432
    (g:Site N.val→SU2)(U:Config N.val)(W:ActualFramePairRoutes N.val I J)
    (z:FrameVec I)(b:ActualFrameInput N.val)
    (h0:∀p,actualOldFrameInputGauge432 g (0:ActualFrameInput N.val) p=0)
    (hd:DifferentiableAt ℝ (fun z'=>actualFrameY U W 0 z') z)
    (hd':DifferentiableAt ℝ (fun z'=>actualFrameY (actualOldJetGaugeField432 g U) W
      (actualOldFrameInputGauge432 g 0) z') (actualOldFrameLogGauge432 (g W.root) z))
    (he:∀ᶠ z' in nhds z,actualFrameY (actualOldJetGaugeField432 g U) W
      (actualOldFrameInputGauge432 g 0) (actualOldFrameLogGauge432 (g W.root) z')=
      actualOldFrameLogGauge432 (g W.root) (actualFrameY U W 0 z'))
    (hB:HasDerivAt (fun t:ℝ=>actualFrameY U W (t • b) z)
      (fderiv ℝ (fun t:ℝ=>actualFrameY U W (t • b) z) 0 1) 0)
    (hBe:∀ᶠ t in nhds (0:ℝ),actualFrameY (actualOldJetGaugeField432 g U) W
      (t • actualOldFrameInputGauge432 g b) (actualOldFrameLogGauge432 (g W.root) z)=
      actualOldFrameLogGauge432 (g W.root) (actualFrameY U W (t • b) z))
    (hH:IsUnit (actualFrameJacobian U W 0 z).det)
    (hH':IsUnit (actualFrameJacobian (actualOldJetGaugeField432 g U) W 0
      (actualOldFrameLogGauge432 (g W.root) z)).det):
    actualFirstReferenceFrameVelocity432 N (actualOldJetGaugeField432 g U) W
      (actualOldFrameLogGauge432 (g W.root) z) (actualOldFrameInputGauge432 g b)=
      actualOldFrameLogGauge432 (g W.root) (actualFirstReferenceFrameVelocity432 N U W z b):=by
  let R:=actualOldFrameLogGaugeLinear432 (I:=I) (g W.root)
  let A:=actualFrameJacobian U W 0 z
  let A':=actualFrameJacobian (actualOldJetGaugeField432 g U) W 0 (R z)
  let y:=fderiv ℝ (fun t:ℝ=>actualFrameY U W (t • b) z) 0 1
  have hz:actualOldFrameInputGauge432 g (0:ActualFrameInput N.val)=0:=funext h0
  have hh:∀v:FrameVec I,A' *ᵥ R v=R (A *ᵥ v):=by
    intro v
    have hp:=actualOldFrameJacobianGauge432 g U 0 W z v hd hd' he
    rw [hz] at hp
    exact hp
  have hbd:=actualOldFrameDirectionalInputGauge432 g U b W z y hB hBe
  have hby:fderiv ℝ (fun t:ℝ=>actualFrameY (actualOldJetGaugeField432 g U) W
      (t • actualOldFrameInputGauge432 g b) (R z)) 0 1=R y:=by
    exact hbd.deriv
  have hh0:=hh (A⁻¹ *ᵥ y)
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A hH,Matrix.one_mulVec] at hh0
  have hsol:=congrArg (fun f:FrameVec I=>A'⁻¹ *ᵥ f) hh0
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul A' hH',Matrix.one_mulVec] at hsol
  unfold actualFirstReferenceFrameVelocity432
  change -(A'⁻¹ *ᵥ (fderiv ℝ (fun t:ℝ=>actualFrameY (actualOldJetGaugeField432 g U) W
      (t • actualOldFrameInputGauge432 g b) (R z)) 0 1))=R (-(A⁻¹ *ᵥ y))
  rw [hby,map_neg,←hsol]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOriginalFrameVelocityGauge432
