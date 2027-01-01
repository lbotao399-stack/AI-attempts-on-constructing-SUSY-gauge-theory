import ActualFrameFlatProjectedY432
import ActualOldCompactGivenMinSameRaw432
import ActualOldFrameAmbientObjective432
import ActualOldFrameYSmoothFromJoint432
import ActualOldNativeMismatchNoiseBall432
import ActualOldNativeRawWeakGaugeReturn432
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

theorem actualOldBasedHessianUniformRadius432:
    ∃ρ:ℝ,0<ρ∧∀A:F,∀z:Z,
      ‖A-actualOldBasedFlatBank432 (I:=I)‖<ρ→‖z‖<ρ→
      ‖actualOldBasedJacobian432 A z-frameH0‖≤1/2:=by
  have hC:ContinuousAt (fun az:E=>actualOldBasedJacobian432 az.1 az.2)
      (actualOldBasedFlatBank432 (I:=I),0):=
    actualOldBasedJacobianContinuous432.continuousAt
  obtain ⟨ρ,hρ,hc⟩:=Metric.continuousAt_iff.mp hC (1/2) (by norm_num)
  refine ⟨ρ,hρ,?_⟩
  intro A z hA hz
  have hd:dist (A,z) (actualOldBasedFlatBank432 (I:=I),0)<ρ:=by
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm,sub_zero,max_lt_iff]
    exact ⟨hA,hz⟩
  have hh:=hc hd
  rw [dist_eq_norm,actualOldBasedFlatJacobianEqH0432] at hh
  exact hh.le

theorem actualOldCompactFundEntryFromChord432(u:SU2)(i j:Fin 2):
    ‖fundamental u i j-(1:Mat2) i j‖≤chord u:=by
  have hu:=physicalUnitNorm u
  have hc:=chord_sq u
  have h1:‖fundamental u 0 0-1‖≤chord u:=by
    have hs:‖fundamental u 0 0-1‖^2≤chord u^2:=by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp [Complex.sub_re,Complex.sub_im]
      nlinarith [sq_nonneg (fundamental u 0 1).re,sq_nonneg (fundamental u 0 1).im]
    simpa only [abs_of_nonneg (norm_nonneg _)] using abs_le_of_sq_le_sq hs (Real.sqrt_nonneg _)
  have h2:‖fundamental u 0 1‖≤chord u:=by
    have hs:‖fundamental u 0 1‖^2≤chord u^2:=by
      rw [Complex.sq_norm,Complex.normSq_apply]
      nlinarith [sq_nonneg ((fundamental u 0 0).re-1),sq_nonneg (fundamental u 0 0).im]
    simpa only [abs_of_nonneg (norm_nonneg _)] using abs_le_of_sq_le_sq hs (Real.sqrt_nonneg _)
  have hf:=fundamental_form u
  fin_cases i <;> fin_cases j
  · simpa using h1
  · simpa using h2
  · change ‖fundamental u 1 0-(1:Mat2) 1 0‖≤chord u
    have h3:=congrArg (fun A:Mat2=>A 1 0) hf
    rw [show fundamental u 1 0= -star (fundamental u 0 1) from h3]
    simpa using h2
  · change ‖fundamental u 1 1-(1:Mat2) 1 1‖≤chord u
    have h3:=congrArg (fun A:Mat2=>A 1 1) hf
    rw [show fundamental u 1 1= star (fundamental u 0 0) from h3]
    rw [show (1:Mat2) 1 1=1 by simp]
    change ‖(starRingEnd ℂ) (fundamental u 0 0)-1‖≤chord u
    have hh:=Complex.norm_conj (fundamental u 0 0-1)
    simp only [map_sub,map_one] at hh
    exact hh.trans_le h1

variable {n:ℕ}[NeZero n]
theorem actualOldBasedPhysicalPairEntry432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(x u:I)(o:FrameOrder):
    fundamental (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) x u o)=
      actualFramePairMatrix U (actualOrderedFrameTable r lift σ) 0 x u o:=by
  unfold actualOldOrderedCompactBasedPair432 actualFramePairMatrix
  simp only [fund_mul,actualFramePathGroupRead432]

theorem actualOldBasedPhysicalBankNorm432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(ε:ℝ)(hε:0≤ε)
    (hW:∀x u o,chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) x u o)≤ε):
    ‖(fun x u o i j=>actualFramePairMatrix U (actualOrderedFrameTable r lift σ) 0 x u o i j)-
      actualOldBasedFlatBank432 (I:=I)‖≤ε:=by
  simp only [pi_norm_le_iff_of_nonneg hε,Pi.sub_apply,actualOldBasedFlatBank432]
  intro x u o i j
  rw [←actualOldBasedPhysicalPairEntry432]
  exact (actualOldCompactFundEntryFromChord432 _ i j).trans (hW x u o)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedHessianUniformRadius432
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedPhysicalBankNorm432

/-! ActualOldFrameBasedWeakChart432 -/

/-! Literal actual compact weak uniqueness chart populated from the
finite based pair-bank radius, not a physical-volume Hessian callback. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldBasedMatrixBank432 I
local notation "logCap" => actualOldCompactWeakLogBound432 I

theorem actualOldBasedLogCapLinear432(ε:ℝ):(logCap ε)=(logCap 1)*ε:=by
  unfold actualOldCompactWeakLogBound432
  ring

theorem actualOldBasedLogCapNonneg432(ε:ℝ)(hε:0≤ε):0≤(logCap ε):=by
  unfold actualOldCompactWeakLogBound432
  positivity

theorem actualOldBasedWeakRadiusChoice432:
    ∃ρ ε0:ℝ,0<ρ∧0<ε0∧
      (∀A:F,∀z:Z,‖A-actualOldBasedFlatBank432 (I:=I)‖<ρ→‖z‖<ρ→
        ‖actualOldBasedJacobian432 A z-frameH0‖≤1/2)∧
      (∀ε:ℝ,0≤ε→ε≤ε0→ε<ρ∧(logCap ε)<ρ∧(logCap ε)<Real.pi):=by
  obtain ⟨ρ,hρ,hcap⟩:=actualOldBasedHessianUniformRadius432 (I:=I)
  let c:=(logCap 1)
  have hc:0≤c:=actualOldBasedLogCapNonneg432 1 (by norm_num)
  let μ:=min ρ Real.pi
  have hμ:0<μ:=lt_min hρ Real.pi_pos
  let ε0:=μ/(2*(1+c))
  have h0:0<ε0:=by unfold ε0; positivity
  refine ⟨ρ,ε0,hρ,h0,hcap,?_⟩
  intro ε hε he
  have hh:(2*(1+c))*ε0=μ:=by unfold ε0; field_simp
  have hden:0≤2*(1+c):=by positivity
  have hmul:=mul_le_mul_of_nonneg_left he hden
  rw [hh] at hmul
  have h1:ε<μ:=by
    have h2:0≤c*ε:=mul_nonneg hc hε
    nlinarith
  have hB:(logCap ε)<μ:=by
    rw [actualOldBasedLogCapLinear432]
    change c*ε<μ
    nlinarith [mul_nonneg hc hε]
  exact ⟨h1.trans_le (min_le_left _ _),hB.trans_le (min_le_left _ _),hB.trans_le (min_le_right _ _)⟩

/-- Actual selected fixed-I numerical radii, independent of volume. -/
def actualOldBasedWeakRho432(I:Type)[Fintype I][Nonempty I][DecidableEq I]:ℝ:=
  Classical.choose (actualOldBasedWeakRadiusChoice432 (I:=I))
def actualOldBasedWeakThreshold432(I:Type)[Fintype I][Nonempty I][DecidableEq I]:ℝ:=
  Classical.choose (Classical.choose_spec (actualOldBasedWeakRadiusChoice432 (I:=I)))
theorem actualOldBasedWeakThresholdSpec432:
    0<actualOldBasedWeakRho432 I∧0<actualOldBasedWeakThreshold432 I∧
      (∀A:F,∀z:Z,‖A-actualOldBasedFlatBank432 (I:=I)‖<actualOldBasedWeakRho432 I→
        ‖z‖<actualOldBasedWeakRho432 I→‖actualOldBasedJacobian432 A z-frameH0‖≤1/2)∧
      (∀ε:ℝ,0≤ε→ε≤actualOldBasedWeakThreshold432 I→
        ε<actualOldBasedWeakRho432 I∧(logCap ε)<actualOldBasedWeakRho432 I∧(logCap ε)<Real.pi):=
  Classical.choose_spec (Classical.choose_spec (actualOldBasedWeakRadiusChoice432 (I:=I)))

variable {n:ℕ}[NeZero n]
theorem actualOldBasedWeakConvexChart432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (ρ ε:ℝ)(hε:0≤ε)(hερ:ε<ρ)(hBρ:(logCap ε)<ρ)
    (hcap:∀A:F,∀z:Z,‖A-actualOldBasedFlatBank432 (I:=I)‖<ρ→‖z‖<ρ→
      ‖actualOldBasedJacobian432 A z-frameH0‖≤1/2)
    (hW:∀x u o,chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) x u o)≤ε):
    ∃s:Set Z,Convex ℝ s∧
      (∀z:Z,(∀p:FrameSlot I,|z p|≤(logCap ε))→z∈s)∧
      (∀z∈s,‖actualFrameJacobian U (actualOrderedFrameTable r lift σ) 0 z-frameH0‖≤1/2):=by
  let s:=Metric.closedBall (0:Z) ((logCap ε))
  have hb:0≤(logCap ε):=actualOldBasedLogCapNonneg432 ε hε
  refine ⟨s,convex_closedBall _ _,?_,?_⟩
  · intro z hz
    change dist z 0≤(logCap ε)
    rw [dist_zero_right,pi_norm_le_iff_of_nonneg hb]
    exact hz
  · intro z hz
    have hzn:‖z‖≤(logCap ε):=by simpa [s,Metric.mem_closedBall,dist_zero_right] using hz
    have hA:=actualOldBasedPhysicalBankNorm432 U r lift σ ε hε hW
    have hh:=hcap (fun x u o i j=>actualFramePairMatrix U (actualOrderedFrameTable r lift σ) 0 x u o i j)
      z (hA.trans_lt hερ) (hzn.trans_lt hBρ)
    rw [actualOldBasedJacobianPhysical432] at hh
    exact hh
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedWeakRadiusChoice432
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedWeakConvexChart432

/-! ActualOldNativeRawQLocalFromBall432 -/

/-! True same-tag raw Q gauge equality only at actual nonzero noise
column support; common coarse gauge extended through real parent. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualReplicaParent851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualRepairPathCompatibility851
open scoped BigOperators Matrix Matrix.Norms.Operator
set_option quotPrecheck false
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(hδQ:δQ≤1)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W:Config M.val)
variable (a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(R:ℕ)
variable (g:XuGap.ActualFiniteSU2OverlapU01.Site M.val→SU2)
local notation "gf" => (fun x:XuGap.ActualFiniteSU2OverlapU01.Site N.val=>g (physicalParent (m:=M.val) step.L x))
local notation "Ug" => actualOldLocalGaugeField432 gf U
local notation "Ubg" => actualOldLocalGaugeField432 gf Ubar
local notation "Wg" => actualOldLocalGaugeField432 g W
local notation "Q" => rawPredictor432 G U a b hδQ
local notation "Qg" => actualOldLocalGaugeField432 g Q
local notation "Y" => registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step row v Ug Ubg Wg Qg R
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val
local notation "Z" => FrameVec I
local notation "F" => ActualOldBasedMatrixBank432 I

variable (D K:ℕ)(δ:ℝ)
local notation "eps" => 3*(K:ℝ)*δ
set_option maxHeartbeats 2500000 in
theorem actualOldNativeRawQLocalFromBall432
    (q:CC C)(hδ:0≤δ)
    (hD:3*(R/step.L)+4*(K/step.L)+10≤D)(hL:step.L≤K)
    (hLift:∀i:I,(canonicalRoute (T.lift i)).length≤K)
    (hPair:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRoot:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (hFine:∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1.1) D,chord (Ug e)≤δ)
    (ρ:ℝ)(hερ:eps<ρ)(hBρ:actualOldCompactWeakLogBound432 I eps<ρ)
    (hBπ:actualOldCompactWeakLogBound432 I eps<Real.pi)
    (hcap:∀A:F,∀z:Z,‖A-actualOldBasedFlatBank432 (I:=I)‖<ρ→‖z‖<ρ→
      ‖actualOldBasedJacobian432 A z-frameH0‖≤1/2)
    (p:BC B)(hp:(Y).M (.inr p) q≠0):
    Qg p.1=rawPredictor432 G Ug a b hδQ p.1:=by
  have hp':(registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step row v Ug Ubg Wg
      (rawPredictor432 G Ug a b hδQ) R).M (.inr p) q≠0:=hp
  have hR:=actualOldNativeMismatchNoiseReadFromBall432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    hδQ steps row v Ug Ubg Wg a b R q D K hD hL hLift hPair hRoot p hp'
  have hW:∀y∈({p.1.1,advance p.1.1 p.1.2}:Finset (XuGap.ActualFiniteSU2OverlapU01.Site M.val)),∀i j o,
      chord (actualOldOrderedCompactBasedPair432 Ug
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)) i j o)≤eps:=by
    intro y hy i j o
    rw [actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn Ug y i j o (T.order y)]
    have h1:chord (rawRoot432 G Ug y i (T.order y))≤(K:ℝ)*δ:=by
      unfold rawRoot432
      exact (actualOldLocalWeakRouteChord432 _ _ _ δ hδ (fun e he=>hFine e (hR.2.1 y hy i _ e he))).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hRoot i (T.order y)) hδ)
    have h2:chord (rawPair432 G Ug y i j o)≤(K:ℝ)*δ:=by
      unfold rawPair432
      exact (actualOldLocalWeakRouteChord432 _ _ _ δ hδ (fun e he=>hFine e (hR.1 y hy i j o e he))).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hPair i j o) hδ)
    have h3:chord (rawRoot432 G Ug y j (T.order y))≤(K:ℝ)*δ:=by
      unfold rawRoot432
      exact (actualOldLocalWeakRouteChord432 _ _ _ δ hδ (fun e he=>hFine e (hR.2.1 y hy j _ e he))).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hRoot j (T.order y)) hδ)
    have h12:=nativeChordMul (rawRoot432 G Ug y i (T.order y)) (rawPair432 G Ug y i j o)
    have hh:=nativeChordMul (rawRoot432 G Ug y i (T.order y)*rawPair432 G Ug y i j o)
      (rawRoot432 G Ug y j (T.order y))⁻¹
    rw [chordInv] at hh
    linarith
  have heps:0≤eps:=by positivity
  let s:XuGap.ActualFiniteSU2OverlapU01.Site M.val→Set Z:=fun _=>Metric.closedBall 0 (actualOldCompactWeakLogBound432 I eps)
  have hb:0≤actualOldCompactWeakLogBound432 I eps:=actualOldBasedLogCapNonneg432 eps heps
  have hs:∀y∈({p.1.1,advance p.1.1 p.1.2}:Finset (XuGap.ActualFiniteSU2OverlapU01.Site M.val)),Convex ℝ (s y):=
    fun _ _=>convex_closedBall _ _
  have hbox:∀y∈({p.1.1,advance p.1.1 p.1.2}:Finset (XuGap.ActualFiniteSU2OverlapU01.Site M.val)),∀z:Z,
      (∀i:FrameSlot I,|z i|≤actualOldCompactWeakLogBound432 I eps)→z∈s y:=by
    intro y hy z hz
    change dist z 0≤actualOldCompactWeakLogBound432 I eps
    rw [dist_zero_right,pi_norm_le_iff_of_nonneg hb]
    exact hz
  have hH:∀y∈({p.1.1,advance p.1.1 p.1.2}:Finset (XuGap.ActualFiniteSU2OverlapU01.Site M.val)),∀z∈s y,
      ‖actualFrameJacobian Ug (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)) 0 z-frameH0‖≤1/2:=by
    intro y hy z hz
    have hzn:‖z‖≤actualOldCompactWeakLogBound432 I eps:=by simpa [s,Metric.mem_closedBall,dist_zero_right] using hz
    have hA:=actualOldBasedPhysicalBankNorm432 Ug (fineCenter step.L step.hL hNM y) T.lift (T.order y) eps heps (hW y hy)
    have hh:=hcap _ z (hA.trans_lt hερ) (hzn.trans_lt hBρ)
    rw [actualOldBasedJacobianPhysical432] at hh
    exact hh
  have hh:=actualOldNativeSharedRawBondWeakGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    gf U a b hδQ p.1 eps heps hBπ s hW hs hbox hH
  unfold actualOldLocalGaugeField432
  rw [show physicalParent step.L (fineCenter step.L step.hL hNM p.1.1)=p.1.1 from fineCenterParent _ _ _ _,
    show physicalParent step.L (fineCenter step.L step.hL hNM (advance p.1.1 p.1.2))=advance p.1.1 p.1.2
      from fineCenterParent _ _ _ _] at hh
  exact hh.symm
set_option maxHeartbeats 2500000 in
theorem actualOldNativeRawQLocalFromBallAtThreshold432
    (q:CC C)(hδ:0≤δ)
    (hD:3*(R/step.L)+4*(K/step.L)+10≤D)(hL:step.L≤K)
    (hLift:∀i:I,(canonicalRoute (T.lift i)).length≤K)
    (hPair:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRoot:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (hFine:∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1.1) D,chord (Ug e)≤δ)
    (hEps:eps≤actualOldBasedWeakThreshold432 I)
    (p:BC B)(hp:(Y).M (.inr p) q≠0):
    Qg p.1=rawPredictor432 G Ug a b hδQ p.1:=by
  have hS:=actualOldBasedWeakThresholdSpec432 (I:=I)
  have hε:0≤eps:=by positivity
  obtain ⟨hερ,hBρ,hBπ⟩:=hS.2.2.2 eps hε hEps
  exact actualOldNativeRawQLocalFromBall432 (hNM:=hNM) T axialDecode member decode δF δQ Cn hδQ
    steps row v U Ubar W a b R g D K δ q hδ hD hL hLift hPair hRoot hFine
    (actualOldBasedWeakRho432 I) hερ hBρ hBπ hS.2.2.1 p hp
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawQLocalFromBall432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawQLocalFromBallAtThreshold432
