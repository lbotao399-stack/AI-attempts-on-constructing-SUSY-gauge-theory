import ActualOldFrameAmbientYSmooth432
import ActualOldFrameJacobianGauge432

/-! Actual complete ambient Y partials and literal physical
Jacobian/input slopes, jointly smooth in actual entry arrays. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
local notation "A"=>ActualFrameInput n
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldFrameAmbient432 n
local notation "E"=>F×(A×Z)

def actualOldAmbientJacobian432(F0:F)(W:ActualFramePairRoutes n I J)(a:A)(z:Z):
    Matrix (FrameSlot I) (FrameSlot I) ℝ:=
  fun i j=>(fderiv ℝ (fun z'=>actualOldAmbientFrameY432 F0 W a z') z (Pi.single j 1)) i

def actualOldAmbientInputSlope432(F0:F)(W:ActualFramePairRoutes n I J)(a:A)(z:Z)(b:A):Z:=
  fderiv ℝ (fun a'=>actualOldAmbientFrameY432 F0 W a' z) a b

theorem actualOldAmbientJacobianPhysical432(U:Config n)(W:ActualFramePairRoutes n I J)(a:A)(z:Z):
    actualOldAmbientJacobian432 (actualOldFrameAmbientPhysical432 U) W a z=actualFrameJacobian U W a z:=by
  ext i j
  unfold actualOldAmbientJacobian432 actualFrameJacobian
  simp_rw [actualOldAmbientFrameYPhysical432]

theorem actualOldAmbientInputSlopePhysical432(U:Config n)(W:ActualFramePairRoutes n I J)(a:A)(z:Z)(b:A):
    actualOldAmbientInputSlope432 (actualOldFrameAmbientPhysical432 U) W a z b=
      fderiv ℝ (fun a'=>actualFrameY U W a' z) a b:=by
  unfold actualOldAmbientInputSlope432
  simp_rw [actualOldAmbientFrameYPhysical432]

theorem actualOldAmbientJacobianJointRead432(F0:F)(W:ActualFramePairRoutes n I J)(a:A)(z:Z)(i j:FrameSlot I):
    actualOldAmbientJacobian432 F0 W a z i j=
      (fderiv ℝ (fun az:E=>actualOldAmbientFrameY432 az.1 W az.2.1 az.2.2) (F0,(a,z))
        (0,(0,Pi.single j 1))) i:=by
  let P:Z→E:=fun z=>(F0,(a,z))
  let R:Z→L[ℝ]E:=(0:Z→L[ℝ]F).prod ((0:Z→L[ℝ]A).prod (ContinuousLinearMap.id ℝ Z))
  have hP:HasFDerivAt P R z:=by
    have h1:HasFDerivAt (fun _:Z=>F0) (0:Z→L[ℝ]F) z:=hasFDerivAt_const _ _
    have h2:HasFDerivAt (fun _:Z=>a) (0:Z→L[ℝ]A) z:=hasFDerivAt_const _ _
    have h3:HasFDerivAt (fun z:Z=>z) (ContinuousLinearMap.id ℝ Z) z:=hasFDerivAt_id _
    exact h1.prodMk (h2.prodMk h3)
  let S:=fun az:E=>actualOldAmbientFrameY432 az.1 W az.2.1 az.2.2
  have hd:HasFDerivAt S (fderiv ℝ S (F0,(a,z))) (F0,(a,z)):=
    ((actualOldAmbientFrameYSmooth432 W).differentiable (by simp) (F0,(a,z))).hasFDerivAt
  have hc:HasFDerivAt (S ∘ P) ((fderiv ℝ S (F0,(a,z))).comp R) z:=hd.comp z hP
  exact congrArg (fun T:Z→L[ℝ]Z=>T (Pi.single j 1) i) hc.fderiv

theorem actualOldAmbientInputSlopeJointRead432(F0:F)(W:ActualFramePairRoutes n I J)(a:A)(z:Z)(b:A):
    actualOldAmbientInputSlope432 F0 W a z b=
      fderiv ℝ (fun az:E=>actualOldAmbientFrameY432 az.1 W az.2.1 az.2.2) (F0,(a,z)) (0,(b,0)):=by
  let P:A→E:=fun a=>(F0,(a,z))
  let R:A→L[ℝ]E:=(0:A→L[ℝ]F).prod ((ContinuousLinearMap.id ℝ A).prod (0:A→L[ℝ]Z))
  have hP:HasFDerivAt P R a:=by
    have h1:HasFDerivAt (fun _:A=>F0) (0:A→L[ℝ]F) a:=hasFDerivAt_const _ _
    have h2:HasFDerivAt (fun a:A=>a) (ContinuousLinearMap.id ℝ A) a:=hasFDerivAt_id _
    have h3:HasFDerivAt (fun _:A=>z) (0:A→L[ℝ]Z) a:=hasFDerivAt_const _ _
    exact h1.prodMk (h2.prodMk h3)
  let S:=fun az:E=>actualOldAmbientFrameY432 az.1 W az.2.1 az.2.2
  have hd:HasFDerivAt S (fderiv ℝ S (F0,(a,z))) (F0,(a,z)):=
    ((actualOldAmbientFrameYSmooth432 W).differentiable (by simp) (F0,(a,z))).hasFDerivAt
  have hc:HasFDerivAt (S ∘ P) ((fderiv ℝ S (F0,(a,z))).comp R) a:=hd.comp a hP
  exact congrArg (fun T:A→L[ℝ]Z=>T b) hc.fderiv

theorem actualOldAmbientJacobianEntrySmooth432(W:ActualFramePairRoutes n I J)(i j:FrameSlot I):
    ContDiff ℝ ⊤ (fun az:E=>actualOldAmbientJacobian432 az.1 W az.2.1 az.2.2 i j):=by
  let S:=fun az:E=>actualOldAmbientFrameY432 az.1 W az.2.1 az.2.2
  have hS:ContDiff ℝ ⊤ S:=actualOldAmbientFrameYSmooth432 W
  have hf:ContDiff ℝ ⊤ (fun az:E=>fderiv ℝ S az):=hS.fderiv_right (by simp)
  have hc:ContDiff ℝ ⊤ (fun _:E=>((0,(0,Pi.single j (1:ℝ))):E)):=contDiff_const
  have ha:=contDiff_pi.mp (hf.clm_apply hc) i
  convert ha using 1
  funext az
  exact actualOldAmbientJacobianJointRead432 az.1 W az.2.1 az.2.2 i j

theorem actualOldAmbientInputSlopeSmooth432(W:ActualFramePairRoutes n I J)(b:A):
    ContDiff ℝ ⊤ (fun az:E=>actualOldAmbientInputSlope432 az.1 W az.2.1 az.2.2 b):=by
  let S:=fun az:E=>actualOldAmbientFrameY432 az.1 W az.2.1 az.2.2
  have hS:ContDiff ℝ ⊤ S:=actualOldAmbientFrameYSmooth432 W
  have hf:ContDiff ℝ ⊤ (fun az:E=>fderiv ℝ S az):=hS.fderiv_right (by simp)
  have hc:ContDiff ℝ ⊤ (fun _:E=>((0,(b,0)):E)):=contDiff_const
  have ha:=hf.clm_apply hc
  convert ha using 1
  funext az
  exact actualOldAmbientInputSlopeJointRead432 az.1 W az.2.1 az.2.2 b
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientJacobianEntrySmooth432
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientInputSlopeSmooth432
