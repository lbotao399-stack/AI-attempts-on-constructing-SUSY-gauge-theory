import ActualFrameObjectiveSmooth432
import ActualFirstProtectedPredictorReadAgreement432
import ActualFirstFlatProtectedFrameBase432
import ActualFirstMeasuredPredictorDirectionalLinear432
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth actual rooted connector sample/mean, then differentiable
normalized mean on the literal protected nonzero branch. At the
rebuilt flat record mean=I, using actual L^(4J) ordered choices.
This removes the derivative hypotheses from the finite dQ receiver. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n] {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFirstProtectedRootFrameSmooth432
    (Ubar:Config n)(root:Site n)(lift:I→LiftVector)(σ:FrameOrder)(r0 x:I):
    ContDiff ℝ ⊤ (fun p:ActualFrameInput n×FrameVec I=>
      actualFirstProtectedRootFrameMatrix432 Ubar root lift σ p.1 p.2 r0 x):=by
  unfold actualFirstProtectedRootFrameMatrix432
  apply actualFrameMatrixMulSmooth432
  · apply actualFrameMatrixMulSmooth432
    · apply actualFrameExpSmooth432.comp
      apply contDiff_pi.mpr
      intro c
      exact ((contDiff_apply _).comp contDiff_snd).neg
    · apply actualFrameExpSmooth432.comp
      apply contDiff_pi.mpr
      intro c
      exact (contDiff_apply _).comp contDiff_snd
  · exact (actualFramePathSmooth432 Ubar _ _).comp contDiff_fst

theorem actualFirstProtectedRootFrameInverseSmooth432
    (Ubar:Config n)(root:Site n)(lift:I→LiftVector)(σ:FrameOrder)(r0 x:I):
    ContDiff ℝ ⊤ (fun p:ActualFrameInput n×FrameVec I=>
      actualFirstProtectedRootFrameInverse432 Ubar root lift σ p.1 p.2 r0 x):=by
  unfold actualFirstProtectedRootFrameInverse432
  apply actualFrameMatrixMulSmooth432
  · apply actualFrameMatrixMulSmooth432
    · exact (actualFramePathSmooth432 Ubar _ _).comp contDiff_fst
    · apply actualFrameExpSmooth432.comp
      apply contDiff_pi.mpr
      intro c
      exact ((contDiff_apply _).comp contDiff_snd).neg
  · apply actualFrameExpSmooth432.comp
    apply contDiff_pi.mpr
    intro c
    exact (contDiff_apply _).comp contDiff_snd

theorem actualFirstProtectedConnectorMeanSmooth432
    (Ubar:Config n)(rootL rootR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)
    (r0:I)(L J:ℕ)(axis:Fin 4)(member:ActualFirstVariableOffsetChoice L J→I):
    ContDiff ℝ ⊤ (fun p:ActualFrameInput n×FrameVec I×FrameVec I=>
      actualFirstProtectedConnectorMean432 Ubar rootL rootR lift σL σR
        p.1 p.2.1 p.2.2 r0 L J axis member):=by
  unfold actualFirstProtectedConnectorMean432
  apply contDiff_const.smul
  apply ContDiff.sum
  intro d hd
  apply actualFrameMatrixMulSmooth432
  · apply actualFrameMatrixMulSmooth432
    · exact (actualFirstProtectedRootFrameSmooth432 Ubar rootL lift σL r0
        (member d)).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    · exact (actualFramePathSmooth432 Ubar _ _).comp contDiff_fst
  · exact (actualFirstProtectedRootFrameInverseSmooth432 Ubar rootR lift σR r0
      (member d)).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))

open Matrix in
theorem actualFirstProtectedMeanRadicandSmooth432:
    ContDiff ℝ ⊤ (fun Q:Mat2=>(Matrix.trace (star Q*Q)).re/2):=by
  have hStar:ContDiff ℝ ⊤ (fun Q:Mat2=>star Q):=by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    change ContDiff ℝ ⊤ (fun Q:Mat2=>star (Q j i))
    exact Complex.conjCLE.contDiff.comp (contDiff_apply_apply j i)
  exact (actualFrameTraceRealSmooth432
    (actualFrameMatrixMulSmooth432 hStar contDiff_id)).div_const 2

/-- Only the genuine radicand nonzero guard is needed; no
global smoothness of sqrt/inverse on arbitrary matrix mean. -/
theorem actualFirstProtectedNormalizedMeanDifferentiable432 (Q:Mat2)
    (h:0<(Matrix.trace (star Q*Q)).re/2):
    DifferentiableAt ℝ actualFirstProtectedNormalizedMean432 Q:=by
  have hR:=actualFirstProtectedMeanRadicandSmooth432
  have hs:ContDiffAt ℝ (1:ℕ∞ω) (fun M:Mat2=>
      Real.sqrt ((Matrix.trace (star M*M)).re/2)) Q:=
    (hR.of_le (by simp)).contDiffAt.sqrt (ne_of_gt h)
  have hc:ContDiffAt ℝ (1:ℕ∞ω) (fun M:Mat2=>
      (Real.sqrt ((Matrix.trace (star M*M)).re/2):ℂ)) Q:=
    Complex.ofRealCLM.contDiff.contDiffAt.comp Q hs
  have hne:(Real.sqrt ((Matrix.trace (star Q*Q)).re/2):ℂ)≠0:=by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.2 h)
  unfold actualFirstProtectedNormalizedMean432
  exact ((hc.inv hne).smul contDiffAt_id).differentiableAt (by norm_num)

variable (N:ℕ+) {L J:ℕ}

/-- Literal actual joint Ψ derivative receipt on the rebuilt flat
record D; no arbitrary generic nonzero normalization assumption. -/
theorem actualFirstFlatJointMeanDifferentiable432
    (cutN:Paper.Lattice N)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hL:0<L)(hzL:D.zL=0)(hzR:D.zR=0):
    DifferentiableAt ℝ
      (actualFirstProtectedJointMean432 N
        (sourceConfig N cutN (Paper.fermionLinks (Paper.trivialField (N*2)))) D)
      (0,D.zL,D.zR):=by
  let Ubar:=sourceConfig N cutN (Paper.fermionLinks (Paper.trivialField (N*2)))
  let f:=fun p:ActualFrameInput N.val×FrameVec I×FrameVec I=>
    actualFirstProtectedConnectorMean432 Ubar D.rootL D.rootR D.lift D.σL D.σR
      p.1 p.2.1 p.2.2 D.r0 L J D.axis D.member
  have hF:ContDiff ℝ ⊤ f:=
    actualFirstProtectedConnectorMeanSmooth432 Ubar D.rootL D.rootR D.lift D.σL D.σR
      D.r0 L J D.axis D.member
  have h0:f (0,D.zL,D.zR)=1:=by
    dsimp [f,Ubar]
    rw [actualFirstFlatMIDCopy432,hzL,hzR]
    exact actualFirstFlatProtectedConnectorMean432 D.rootL D.rootR D.lift D.σL D.σR
      D.r0 L J hL D.axis D.member
  have hQ:=actualFirstProtectedNormalizedMeanDifferentiable432
    (f (0,D.zL,D.zR)) (by rw [h0]; norm_num [Matrix.trace,Fin.sum_univ_two])
  exact hQ.comp _ (hF.differentiable (by simp) _)

/-- Complete actual flat dQ contraction with no differentiability
premises. Remaining physical receipt is the same DΨ derivative
identity with the rooted stationary K1, not an abstract row. -/
theorem actualFirstFlatDQFullContractionActual432
    (cutN:Paper.Lattice N)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hL:0<L)(hzL:D.zL=0)(hzR:D.zR=0)(a:Fin 3)(A:FineCol N→ℝ):
    let Ubar:=sourceConfig N cutN (Paper.fermionLinks (Paper.trivialField (N*2)))
    (∑ q:FineCol N,A q*actualFirstReferenceDQValue432 N cutN
      (Paper.trivialField (N*2)) D a q)=
      colorCoeff (fderiv ℝ (actualFirstProtectedJointMean432 N Ubar D)
        (0,D.zL,D.zR)
        (actualFirstProtectedJointVelocity432 N Ubar D
          (actualFirstFlatMIDFieldDerivative432 N cutN A))*
          star (actualFirstReferencePredictorMatrix432 N cutN (Paper.trivialField (N*2)) D)) a:=by
  exact actualFirstFlatDQFullContraction432 N cutN D a A
    (actualFrameYInputDifferentiable432 _ _ _)
    (actualFrameYInputDifferentiable432 _ _ _)
    (actualFirstFlatJointMeanDifferentiable432 N cutN D hL hzL hzR)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstProtectedConnectorMeanSmooth432
#print axioms Step17Source.Occupied.HardTwo.actualFirstFlatJointMeanDifferentiable432
#print axioms Step17Source.Occupied.HardTwo.actualFirstFlatDQFullContractionActual432
