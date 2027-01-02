import ActualFrameFlatProjectedY432
import ActualOldCompactGivenMinSameRaw432
import ActualOldFramePathEntrySmooth432
import ActualOldFrameYSmoothFromJoint432
import ActualOldOrderedFrameRouteCertificate432
/-! Actual fixed-I Hessian weak radius supplies true original local raw Q gauge agreement on nonzero noise support. -/

/-! ActualOldFrameBasedWeakChartComplete432 -/

/-! Complete fixed-I actual pair-bank weak Hessian source. -/

/-! ActualOldFrameBasedAmbientObjective432 -/

/-! Actual frame-frame zero-input objective depends only on the complete
based pair matrix bank, a fixed finite parameter independent of period. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I]
abbrev ActualOldBasedMatrixBank432 (I:Type):Type:=I→I→FrameOrder→Fin 2→Fin 2→ℂ
local notation "E" => ActualOldBasedMatrixBank432 I×FrameVec I

def actualOldBasedObjective432(A:ActualOldBasedMatrixBank432 I)(z:FrameVec I):ℝ:=
  ((Fintype.card I:ℝ)^2)⁻¹*
    ∑x:I,∑u:I,∑o:FrameOrder,(1/24:ℝ)*
      (1-(1/2:ℝ)*traceReal
        (actualFrameExp (fun c=>z (x,c))*Matrix.of (A x u o)*
         actualFrameExp (fun c=>-z (u,c))))

theorem actualOldBasedResidualEntrySmooth432(x u:I)(o:FrameOrder)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun az:E=>(actualFrameExp (fun c=>az.2 (x,c))*
      Matrix.of (az.1 x u o)*actualFrameExp (fun c=>-az.2 (u,c))) i j):=by
  apply actualOldMatrixEntryProductSmooth432
  · intro i j
    apply actualOldMatrixEntryProductSmooth432
    · intro i j
      have h:ContDiff ℝ ⊤ (fun p:E=>fun c:Fin 3=>p.2 (x,c)):=by fun_prop
      exact (actualFrameExpEntrySmooth432 i j).comp h
    · intro i j
      change ContDiff ℝ ⊤ (fun az:E=>az.1 x u o i j)
      exact ((contDiff_pi.mp ((contDiff_pi.mp ((contDiff_pi.mp ((contDiff_pi.mp ((contDiff_pi.mp contDiff_fst) x)) u)) o)) i)) j)
  · intro i j
    have h:ContDiff ℝ ⊤ (fun p:E=>fun c:Fin 3=>-p.2 (u,c)):=by fun_prop
    exact (actualFrameExpEntrySmooth432 i j).comp h

theorem actualOldBasedObjectiveSmooth432:
    ContDiff ℝ ⊤ (fun az:E=>actualOldBasedObjective432 az.1 az.2):=by
  unfold actualOldBasedObjective432
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro x _
  apply ContDiff.sum
  intro u _
  apply ContDiff.sum
  intro o _
  apply ContDiff.mul contDiff_const
  apply ContDiff.sub contDiff_const
  apply ContDiff.mul contDiff_const
  unfold traceReal Matrix.trace
  have hh:ContDiff ℝ ⊤ (fun az:E=>∑i:Fin 2,
      (actualFrameExp (fun c=>az.2 (x,c))*Matrix.of (az.1 x u o)*
        actualFrameExp (fun c=>-az.2 (u,c))) i i):=by
    apply ContDiff.sum
    intro i _
    exact actualOldBasedResidualEntrySmooth432 x u o i i
  exact Complex.reCLM.contDiff.comp hh

variable {n:ℕ}[NeZero n]
theorem actualOldBasedObjectivePhysical432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(z:FrameVec I):
    actualOldBasedObjective432
      (fun x u o=>actualFramePairMatrix U (actualOrderedFrameTable r lift σ) 0 x u o) z=
      actualFrameObjective U (actualOrderedFrameTable r lift σ) 0 z:=by
  rfl
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedObjectiveSmooth432
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedObjectivePhysical432

/-! ActualOldFrameBasedAmbientYSmooth432 -/

/-! Actual completed Y on a joint ambient physical matrix array,
with exact original physical reentry. Only partial derivatives
in the genuine frame and input directions, same fixed objective. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldBasedMatrixBank432 I
local notation "E"=>F×Z

def actualOldBasedFrameGradient432(F0:F)(z:Z):Z:=
  fun p=>fderiv ℝ (fun zz:Z=>actualOldBasedObjective432 F0 zz) z (Pi.single p 1)

set_option maxHeartbeats 1000000 in
theorem actualOldBasedFrameGradientJointRead432(F0:F)(z:Z)(p:FrameSlot I):
    actualOldBasedFrameGradient432 F0 z p=
      fderiv ℝ (fun az:E=>actualOldBasedObjective432 az.1 az.2) (F0,z)
        (0,Pi.single p 1):=by
  let P:Z→E:=fun z=>(F0,z)
  let R:Z→L[ℝ]E:=(0:Z→L[ℝ]F).prod (ContinuousLinearMap.id ℝ Z)
  have hP:HasFDerivAt P R z:=by
    have h1:HasFDerivAt (fun _:Z=>F0) (0:Z→L[ℝ]F) z:=hasFDerivAt_const _ _
    have h3:HasFDerivAt (fun z:Z=>z) (ContinuousLinearMap.id ℝ Z) z:=hasFDerivAt_id _
    exact h1.prodMk h3
  let S:=fun az:E=>actualOldBasedObjective432 az.1 az.2
  have hd:HasFDerivAt S (fderiv ℝ S (F0,z)) (F0,z):=
    ((actualOldBasedObjectiveSmooth432).differentiable (by simp) (F0,z)).hasFDerivAt
  have hc:HasFDerivAt (S ∘ P) ((fderiv ℝ S (F0,z)).comp R) z:=hd.comp z hP
  exact congrArg (fun T:Z→L[ℝ]ℝ=>T (Pi.single p 1)) hc.fderiv

set_option maxHeartbeats 1000000 in
theorem actualOldBasedFrameGradientJointSmooth432:
    ContDiff ℝ ⊤ (fun az:E=>actualOldBasedFrameGradient432 az.1 az.2):=by
  apply contDiff_pi.mpr
  intro p
  let S:=fun az:E=>actualOldBasedObjective432 az.1 az.2
  have hS:ContDiff ℝ ⊤ S:=actualOldBasedObjectiveSmooth432
  have hf:ContDiff ℝ ⊤ (fun az:E=>fderiv ℝ S az):=hS.fderiv_right (by simp)
  have hc:ContDiff ℝ ⊤ (fun _:E=>((0,Pi.single p (1:ℝ)):E)):=contDiff_const
  have ha:=hf.clm_apply hc
  convert ha using 1
  funext az
  exact actualOldBasedFrameGradientJointRead432 az.1 az.2 p

def actualOldBasedFrameY432(F0:F)(z:Z):Z:=
  (Fintype.card I:ℝ) • (frameP *ᵥ actualOldBasedFrameGradient432 F0 (frameP *ᵥ z))+
    (1-frameP)*ᵥz

set_option maxHeartbeats 1200000 in
theorem actualOldBasedFrameYComponentSmooth432(p:FrameSlot I):
    ContDiff ℝ ⊤ (fun az:E=>actualOldBasedFrameY432 az.1 az.2 p):=by
  have hp:ContDiff ℝ ⊤ (fun az:E=>frameP *ᵥ az.2):=by
    apply contDiff_pi.mpr
    intro q
    simp only [Matrix.mulVec,dotProduct]
    apply ContDiff.sum
    intro j _
    exact ContDiff.mul contDiff_const (by fun_prop)
  have hG:ContDiff ℝ ⊤ (fun az:E=>actualOldBasedFrameGradient432 az.1 (frameP *ᵥ az.2)):=by
    have hh:ContDiff ℝ ⊤ (fun az:E=>(az.1,frameP *ᵥ az.2)):=
      contDiff_fst.prodMk hp
    exact (actualOldBasedFrameGradientJointSmooth432).comp hh
  have h1:ContDiff ℝ ⊤ (fun az:E=>(frameP *ᵥ actualOldBasedFrameGradient432 az.1 (frameP *ᵥ az.2)) p):=by
    simp only [Matrix.mulVec,dotProduct]
    apply ContDiff.sum
    intro j _
    exact ContDiff.mul contDiff_const (contDiff_pi.mp hG j)
  have h2:ContDiff ℝ ⊤ (fun az:E=>((1-frameP) *ᵥ az.2) p):=by
    simp only [Matrix.mulVec,dotProduct]
    apply ContDiff.sum
    intro j _
    exact ContDiff.mul contDiff_const (by fun_prop)
  simpa [actualOldBasedFrameY432,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using
    (ContDiff.mul (contDiff_const (c:=(Fintype.card I:ℝ))) h1).add h2

theorem actualOldBasedFrameYSmooth432:
    ContDiff ℝ ⊤ (fun az:E=>actualOldBasedFrameY432 az.1 az.2):=
  contDiff_pi.mpr (actualOldBasedFrameYComponentSmooth432)

variable {n:ℕ}[NeZero n]
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
theorem actualOldBasedFrameGradientPhysical432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(z:Z):
    actualOldBasedFrameGradient432
      (fun x u o=>actualFramePairMatrix U (actualOrderedFrameTable r lift σ) 0 x u o) z=
      actualFrameGradient U (actualOrderedFrameTable r lift σ) 0 z:=by
  funext p
  unfold actualOldBasedFrameGradient432 actualFrameGradient
  simp_rw [actualOldBasedObjectivePhysical432]
theorem actualOldBasedFrameYPhysical432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(z:Z):
    actualOldBasedFrameY432
      (fun x u o=>actualFramePairMatrix U (actualOrderedFrameTable r lift σ) 0 x u o) z=
      actualFrameY U (actualOrderedFrameTable r lift σ) 0 z:=by
  simp [actualOldBasedFrameY432,actualFrameY,actualOldBasedFrameGradientPhysical432]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedFrameYPhysical432
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedFrameYSmooth432

/-! ActualOldFrameBasedAmbientJacobian432 -/

/-! Actual complete ambient Y partials and literal physical
Jacobian/input slopes, jointly smooth in actual entry arrays. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldBasedMatrixBank432 I
local notation "E"=>F×Z

def actualOldBasedJacobian432(F0:F)(z:Z):
    Matrix (FrameSlot I) (FrameSlot I) ℝ:=
  fun i j=>(fderiv ℝ (fun z'=>actualOldBasedFrameY432 F0 z') z (Pi.single j 1)) i

theorem actualOldBasedJacobianJointRead432(F0:F)(z:Z)(i j:FrameSlot I):
    actualOldBasedJacobian432 F0 z i j=
      (fderiv ℝ (fun az:E=>actualOldBasedFrameY432 az.1 az.2) (F0,z)
        (0,Pi.single j 1)) i:=by
  let P:Z→E:=fun z=>(F0,z)
  let R:Z→L[ℝ]E:=(0:Z→L[ℝ]F).prod (ContinuousLinearMap.id ℝ Z)
  have hP:HasFDerivAt P R z:=by
    have h1:HasFDerivAt (fun _:Z=>F0) (0:Z→L[ℝ]F) z:=hasFDerivAt_const _ _
    have h3:HasFDerivAt (fun z:Z=>z) (ContinuousLinearMap.id ℝ Z) z:=hasFDerivAt_id _
    exact h1.prodMk h3
  let S:=fun az:E=>actualOldBasedFrameY432 az.1 az.2
  have hd:HasFDerivAt S (fderiv ℝ S (F0,z)) (F0,z):=
    ((actualOldBasedFrameYSmooth432).differentiable (by simp) (F0,z)).hasFDerivAt
  have hc:HasFDerivAt (S ∘ P) ((fderiv ℝ S (F0,z)).comp R) z:=hd.comp z hP
  exact congrArg (fun T:Z→L[ℝ]Z=>T (Pi.single j 1) i) hc.fderiv

theorem actualOldBasedJacobianEntrySmooth432(i j:FrameSlot I):
    ContDiff ℝ ⊤ (fun az:E=>actualOldBasedJacobian432 az.1 az.2 i j):=by
  let S:=fun az:E=>actualOldBasedFrameY432 az.1 az.2
  have hS:ContDiff ℝ ⊤ S:=actualOldBasedFrameYSmooth432
  have hf:ContDiff ℝ ⊤ (fun az:E=>fderiv ℝ S az):=hS.fderiv_right (by simp)
  have hc:ContDiff ℝ ⊤ (fun _:E=>((0,Pi.single j (1:ℝ)):E)):=contDiff_const
  have ha:=contDiff_pi.mp (hf.clm_apply hc) i
  convert ha using 1
  funext az
  exact actualOldBasedJacobianJointRead432 az.1 az.2 i j


open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
variable {n:ℕ}[NeZero n]
theorem actualOldBasedJacobianPhysical432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(z:Z):
    actualOldBasedJacobian432
      (fun x u o=>actualFramePairMatrix U (actualOrderedFrameTable r lift σ) 0 x u o) z=
      actualFrameJacobian U (actualOrderedFrameTable r lift σ) 0 z:=by
  ext i j
  unfold actualOldBasedJacobian432 actualFrameJacobian
  simp_rw [actualOldBasedFrameYPhysical432]

-- Exact finite matrix topology, with operator norm the actual comparison.
open scoped Matrix.Norms.Operator in
theorem actualOldBasedJacobianContinuous432:
    Continuous (fun az:E=>actualOldBasedJacobian432 az.1 az.2):=by
  apply continuous_matrix
  intro i j
  exact (actualOldBasedJacobianEntrySmooth432 (I:=I) i j).continuous
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedJacobianPhysical432
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedJacobianContinuous432

/-! ActualOldFrameBasedUniformHessian432 -/

/-! True fixed-I uniform frame-frame Hessian on complete based
pair bank; no dependence on lattice period or physical array cardinality. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldBasedMatrixBank432 I
local notation "E"=>F×Z
def actualOldBasedFlatBank432 : F:=fun _ _ _ i j=>(1:Mat2) i j

theorem actualOldBasedFlatJacobianEqH0432:
    actualOldBasedJacobian432 (actualOldBasedFlatBank432 (I:=I)) 0=frameH0:=by
  let r:Site 1:=(0,0,0,0)
  let lift:I→LiftVector:=fun _=>0
  let σ:FrameOrder:=1
  let W:=actualOrderedFrameTable r lift σ
  have hA:(fun x u o=>actualFramePairMatrix (fun _=>1) W 0 x u o)=actualOldBasedFlatBank432 (I:=I):=by
    funext x u o i j
    have h:=actualFramePairMatrixFlatZero432 W (0:ActualFrameInput 1) x u o
    simpa only [smul_zero,actualOldBasedFlatBank432] using congrArg (fun A:Mat2=>A i j) h
  rw [←hA,actualOldBasedJacobianPhysical432]
  exact actualFrameFlatJacobianEqH0432 W (actualOrderedFrameRouteCertificate r lift σ)

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedFlatJacobianEqH0432
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedJacobianPhysical432
