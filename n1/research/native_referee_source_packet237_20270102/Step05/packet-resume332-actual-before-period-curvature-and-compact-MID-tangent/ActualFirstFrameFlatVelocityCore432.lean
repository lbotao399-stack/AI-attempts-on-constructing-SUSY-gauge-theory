import Mathlib.Analysis.Calculus.Deriv.Prod
import ActualFrameFlatProjectedY432
import ActualFirstReferenceFrameVelocityCore432

/-! The original B7 physical-frame implicit velocity at identity;
actual completed Hessian and actual ordered pair derivative, arbitrary
physical input, no independent fit. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

theorem actualOldFrameFlatInputLine432
    (W:ActualFramePairRoutes N.val I J)(C:ActualFrameRouteCertificate W)
    (A:ActualFrameInput N.val):
    fderiv ℝ (fun t:ℝ=>actualFrameY (fun _=>1) W (t • A) 0) 0 1=
      (2:ℝ) • actualFramePairInputMean432 W A:=by
  have h : HasDerivAt (fun t:ℝ=>actualFrameY (fun _=>1) W (t • A) 0)
      ((2:ℝ) • actualFramePairInputMean432 W A) 0:=by
    apply hasDerivAt_pi.mpr
    intro p
    simpa [Matrix.mulVec_zero] using actualFrameFlatYEntryTangent432 W C A 0 p
  rw [fderiv_apply_one_eq_deriv]; exact h.deriv

theorem actualOldFrameFlatVelocity432
    (W:ActualFramePairRoutes N.val I J)(C:ActualFrameRouteCertificate W)
    (A:ActualFrameInput N.val):
    actualFirstReferenceFrameVelocity432 N (fun _=>1) W 0 A=
      -actualFramePairInputMean432 W A:=by
  let b:=actualFramePairInputMean432 W A
  have hI : (frameH0 (I:=I))⁻¹=frameH0Inverse:=by
    exact Matrix.inv_eq_left_inv frameH0LeftInverse
  unfold actualFirstReferenceFrameVelocity432
  rw [actualFrameFlatJacobianEqH0432 W C,actualOldFrameFlatInputLine432 N W C]
  dsimp only
  rw [hI]
  congr 1
  change frameH0Inverse *ᵥ ((2:ℝ) • b)=b
  rw [Matrix.mulVec_smul,frameH0Inverse,Matrix.sub_mulVec,Matrix.one_mulVec,
    Matrix.smul_mulVec,show frameP *ᵥ b=b from actualFrameInputMeanProjected432 W C A]
  module

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFrameFlatVelocity432
