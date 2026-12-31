import ActualFrameFlatProjectedY432
import ActualFirstProtectedReferenceDQ432
import ActualFirstRecordStationaryK1Rooted432

/-! Actual nonflat measured dQ bank specialized to its literal
identity-copy flat reference, not a new stationary formula. The
real measured H and directional Y are the actual author H0/G,
so the measured frame velocity equals actual ordered pair mean. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]
local instance (N:ℕ+) : NeZero N.val:=⟨N.ne_zero⟩
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

theorem actualFirstMeasuredFlatDirectionalY432
    (W:ActualFramePairRoutes n I J)(C:ActualFrameRouteCertificate W)
    (A:ActualFrameInput n):
    fderiv ℝ (fun t:ℝ=>actualFrameY (fun _=>1) W (t • A) 0) 0 1=
      (2:ℝ) • actualFramePairInputMean432 W A:=by
  let f:=fun a:ActualFrameInput n=>actualFrameY (fun _=>1) W a 0
  have hD:DifferentiableAt ℝ f 0:=actualFrameYInputDifferentiable432 _ _ _
  have ht:HasDerivAt (fun t:ℝ=>t • A) A 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const A
  have hd:=hD.hasFDerivAt.comp_hasDerivAt_of_eq ht (by simp)
  rw [fderiv_apply_one_eq_deriv]
  change deriv (fun t:ℝ=>f (t • A)) 0=_
  rw [hd.deriv,←actualFrameInputDerivativeMulVec432]
  exact actualFrameFlatInputDerivativeMean432 W C A

theorem actualFirstMeasuredFlatFrameVelocity432
    (N:ℕ+)(W:ActualFramePairRoutes N.val I FrameOrder)
    (C:ActualFrameRouteCertificate W)(A:ActualFrameInput N.val):
    actualFirstReferenceFrameVelocity432 N (fun _=>1) W 0 A=
      -actualFramePairInputMean432 W A:=by
  unfold actualFirstReferenceFrameVelocity432
  rw [actualFrameFlatJacobianEqH0432 W C,actualFirstMeasuredFlatDirectionalY432 W C,
    frameH0Inverse,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    Matrix.mulVec_smul,actualFrameInputMeanProjected432 W C]
  funext p
  simp [Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Identical first velocity as the actual author's stationary
germ. Higher quadratic germ may differ from the linear measured
germ, but cannot affect first derivative at the common flat zero. -/
theorem actualFirstMeasuredFlatVelocityStationary432
    (N:ℕ+)(W:ActualFramePairRoutes N.val I FrameOrder)
    (C:ActualFrameRouteCertificate W)(A:ActualFrameInput N.val):
    actualFirstReferenceFrameVelocity432 N (fun _=>1) W 0 A=
      actualOrdinaryFrameLinearJet W A:=by
  rw [actualFirstMeasuredFlatFrameVelocity432 N W C,
    actualOrdinaryFrameLinearJetMean432 W C A]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstMeasuredFlatVelocityStationary432
