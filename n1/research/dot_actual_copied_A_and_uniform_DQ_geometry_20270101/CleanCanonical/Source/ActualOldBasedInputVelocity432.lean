import ActualOldNativeRawUniformHessian432
import ActualOldFrameAmbientVelocitySmooth432
/-! The actual original frame velocity depends only on the finite bank of
based pair matrix values and their literal directional derivatives. The
bank type is determined by I, not the physical period. This removes the
full ambient lattice from subsequent weak-continuity argument. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Matrix.Norms.Operator
noncomputable section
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

variable {n:ℕ}[NeZero n]
def actualOldPhysicalBasedBank432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(a:ActualFrameInput n):F:=
  fun x u o=>actualFramePairMatrix U (actualOrderedFrameTable r lift σ) a x u o

theorem actualOldBasedObjectivePhysicalAllInput432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (a:ActualFrameInput n)(z:Z):
    actualOldBasedObjective432 (actualOldPhysicalBasedBank432 U r lift σ a) z=
      actualFrameObjective U (actualOrderedFrameTable r lift σ) a z:=rfl

theorem actualOldBasedYPhysicalAllInput432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (a:ActualFrameInput n)(z:Z):
    actualOldBasedFrameY432 (actualOldPhysicalBasedBank432 U r lift σ a) z=
      actualFrameY U (actualOrderedFrameTable r lift σ) a z:=by
  have he:∀z:Z,actualOldBasedFrameGradient432 (actualOldPhysicalBasedBank432 U r lift σ a) z=
      actualFrameGradient U (actualOrderedFrameTable r lift σ) a z:=by
    intro zz
    funext p
    unfold actualOldBasedFrameGradient432 actualFrameGradient
    simp_rw [actualOldBasedObjectivePhysicalAllInput432]
  simp [actualOldBasedFrameY432,actualFrameY,he]

theorem actualOldBasedBankDerivativeRead432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (b:ActualFrameInput n)(A':F)
    (h:HasDerivAt (fun t:ℝ=>actualOldPhysicalBasedBank432 U r lift σ (t • b)) A' 0)(z:Z):
    fderiv ℝ (fun t:ℝ=>actualFrameY U (actualOrderedFrameTable r lift σ) (t • b) z) 0 1=
      actualOldBasedInputSlope432 (actualOldPhysicalBasedBank432 U r lift σ 0) A' z:=by
  let F0:=fun t:ℝ=>actualOldPhysicalBasedBank432 U r lift σ (t • b)
  let Q:=fun e:E=>actualOldBasedFrameY432 e.1 e.2
  have hP:HasDerivAt (fun t:ℝ=>(F0 t,z)) (A',0) 0:=h.prodMk (hasDerivAt_const _ _)
  have hF0:F0 0=actualOldPhysicalBasedBank432 U r lift σ 0:=by simp [F0]
  have hfd:HasFDerivAt Q (fderiv ℝ Q (actualOldPhysicalBasedBank432 U r lift σ 0,z))
      (actualOldPhysicalBasedBank432 U r lift σ 0,z):=
    (actualOldBasedFrameYSmooth432.differentiable (by simp) _).hasFDerivAt
  have hh:=hfd.comp_hasDerivAt_of_eq 0 hP (by rw [hF0])
  have he:(fun t:ℝ=>Q (F0 t,z))=fun t:ℝ=>actualFrameY U (actualOrderedFrameTable r lift σ) (t • b) z:=by
    funext t
    exact actualOldBasedYPhysicalAllInput432 U r lift σ (t • b) z
  change HasDerivAt (fun t=>Q (F0 t,z)) _ 0 at hh
  rw [he] at hh
  rw [fderiv_apply_one_eq_deriv,hh.deriv]
  rfl

theorem actualOldBasedVelocityPhysicalRead432(N:ℕ+)[NeZero N.val](U:Config N.val)
    (r:Site N.val)(lift:I→LiftVector)(σ:FrameOrder)(b:ActualFrameInput N.val)(A':F)
    (h:HasDerivAt (fun t:ℝ=>actualOldPhysicalBasedBank432 U r lift σ (t • b)) A' 0)(z:Z):
    actualOldBasedVelocity432 (actualOldPhysicalBasedBank432 U r lift σ 0) A' z=
      actualFirstReferenceFrameVelocity432 N U (actualOrderedFrameTable r lift σ) z b:=by
  unfold actualOldBasedVelocity432 actualFirstReferenceFrameVelocity432
  rw [←actualOldBasedBankDerivativeRead432 U r lift σ b A' h z]
  unfold actualOldPhysicalBasedBank432
  rw [actualOldBasedJacobianPhysical432]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedInputSlopeContinuous432
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedYPhysicalAllInput432
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedVelocityPhysicalRead432
