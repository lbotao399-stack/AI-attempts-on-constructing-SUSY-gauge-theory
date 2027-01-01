import ActualOldFrameAmbientObjective432
import ActualOldFrameYSmoothFromJoint432

/-! Actual completed Y on a joint ambient physical matrix array,
with exact original physical reentry. Only partial derivatives
in the genuine frame and input directions, same fixed objective. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
local notation "A"=>ActualFrameInput n
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldFrameAmbient432 n
local notation "E"=>F×(A×Z)

def actualOldAmbientFrameGradient432(F0:F)(W:ActualFramePairRoutes n I J)(a:A)(z:Z):Z:=
  fun p=>fderiv ℝ (fun zz:Z=>actualOldAmbientObjective432 F0 W a zz) z (Pi.single p 1)

theorem actualOldAmbientFrameGradientPhysical432(U:Config n)(W:ActualFramePairRoutes n I J)(a:A)(z:Z):
    actualOldAmbientFrameGradient432 (actualOldFrameAmbientPhysical432 U) W a z=actualFrameGradient U W a z:=by
  funext p
  unfold actualOldAmbientFrameGradient432 actualFrameGradient
  simp_rw [actualOldAmbientObjectivePhysical432]

set_option maxHeartbeats 1000000 in
theorem actualOldAmbientFrameGradientJointRead432(F0:F)(W:ActualFramePairRoutes n I J)
    (a:A)(z:Z)(p:FrameSlot I):
    actualOldAmbientFrameGradient432 F0 W a z p=
      fderiv ℝ (fun az:E=>actualOldAmbientObjective432 az.1 W az.2.1 az.2.2) (F0,(a,z))
        (0,(0,Pi.single p 1)):=by
  let P:Z→E:=fun z=>(F0,(a,z))
  let R:Z→L[ℝ]E:=(0:Z→L[ℝ]F).prod ((0:Z→L[ℝ]A).prod (ContinuousLinearMap.id ℝ Z))
  have hP:HasFDerivAt P R z:=by
    have h1:HasFDerivAt (fun _:Z=>F0) (0:Z→L[ℝ]F) z:=hasFDerivAt_const _ _
    have h2:HasFDerivAt (fun _:Z=>a) (0:Z→L[ℝ]A) z:=hasFDerivAt_const _ _
    have h3:HasFDerivAt (fun z:Z=>z) (ContinuousLinearMap.id ℝ Z) z:=hasFDerivAt_id _
    exact h1.prodMk (h2.prodMk h3)
  let S:=fun az:E=>actualOldAmbientObjective432 az.1 W az.2.1 az.2.2
  have hd:HasFDerivAt S (fderiv ℝ S (F0,(a,z))) (F0,(a,z)):=
    ((actualOldAmbientObjectiveSmooth432 W).differentiable (by simp) (F0,(a,z))).hasFDerivAt
  have hc:HasFDerivAt (S ∘ P) ((fderiv ℝ S (F0,(a,z))).comp R) z:=hd.comp z hP
  exact congrArg (fun T:Z→L[ℝ]ℝ=>T (Pi.single p 1)) hc.fderiv

set_option maxHeartbeats 1000000 in
theorem actualOldAmbientFrameGradientJointSmooth432(W:ActualFramePairRoutes n I J):
    ContDiff ℝ ⊤ (fun az:E=>actualOldAmbientFrameGradient432 az.1 W az.2.1 az.2.2):=by
  apply contDiff_pi.mpr
  intro p
  let S:=fun az:E=>actualOldAmbientObjective432 az.1 W az.2.1 az.2.2
  have hS:ContDiff ℝ ⊤ S:=actualOldAmbientObjectiveSmooth432 W
  have hf:ContDiff ℝ ⊤ (fun az:E=>fderiv ℝ S az):=hS.fderiv_right (by simp)
  have hc:ContDiff ℝ ⊤ (fun _:E=>((0,(0,Pi.single p (1:ℝ))):E)):=contDiff_const
  have ha:=hf.clm_apply hc
  convert ha using 1
  funext az
  exact actualOldAmbientFrameGradientJointRead432 az.1 W az.2.1 az.2.2 p

def actualOldAmbientFrameY432(F0:F)(W:ActualFramePairRoutes n I J)(a:A)(z:Z):Z:=
  (Fintype.card I:ℝ) • (frameP *ᵥ actualOldAmbientFrameGradient432 F0 W a (frameP *ᵥ z))+
    (1-frameP)*ᵥz

theorem actualOldAmbientFrameYPhysical432(U:Config n)(W:ActualFramePairRoutes n I J)(a:A)(z:Z):
    actualOldAmbientFrameY432 (actualOldFrameAmbientPhysical432 U) W a z=actualFrameY U W a z:=by
  simp [actualOldAmbientFrameY432,actualFrameY,actualOldAmbientFrameGradientPhysical432]

set_option maxHeartbeats 1200000 in
theorem actualOldAmbientFrameYComponentSmooth432(W:ActualFramePairRoutes n I J)(p:FrameSlot I):
    ContDiff ℝ ⊤ (fun az:E=>actualOldAmbientFrameY432 az.1 W az.2.1 az.2.2 p):=by
  have hp:ContDiff ℝ ⊤ (fun az:E=>frameP *ᵥ az.2.2):=by
    apply contDiff_pi.mpr
    intro q
    simp only [Matrix.mulVec,dotProduct]
    apply ContDiff.sum
    intro j _
    exact ContDiff.mul contDiff_const (by fun_prop)
  have hG:ContDiff ℝ ⊤ (fun az:E=>actualOldAmbientFrameGradient432 az.1 W az.2.1 (frameP *ᵥ az.2.2)):=by
    have hh:ContDiff ℝ ⊤ (fun az:E=>(az.1,(az.2.1,frameP *ᵥ az.2.2))):=
      contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk hp)
    exact (actualOldAmbientFrameGradientJointSmooth432 W).comp hh
  have h1:ContDiff ℝ ⊤ (fun az:E=>(frameP *ᵥ actualOldAmbientFrameGradient432 az.1 W az.2.1 (frameP *ᵥ az.2.2)) p):=by
    simp only [Matrix.mulVec,dotProduct]
    apply ContDiff.sum
    intro j _
    exact ContDiff.mul contDiff_const (contDiff_pi.mp hG j)
  have h2:ContDiff ℝ ⊤ (fun az:E=>((1-frameP) *ᵥ az.2.2) p):=by
    simp only [Matrix.mulVec,dotProduct]
    apply ContDiff.sum
    intro j _
    exact ContDiff.mul contDiff_const (by fun_prop)
  simpa [actualOldAmbientFrameY432,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using
    (ContDiff.mul (contDiff_const (c:=(Fintype.card I:ℝ))) h1).add h2

theorem actualOldAmbientFrameYSmooth432(W:ActualFramePairRoutes n I J):
    ContDiff ℝ ⊤ (fun az:E=>actualOldAmbientFrameY432 az.1 W az.2.1 az.2.2):=
  contDiff_pi.mpr (actualOldAmbientFrameYComponentSmooth432 W)

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientFrameYPhysical432
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientFrameYSmooth432
