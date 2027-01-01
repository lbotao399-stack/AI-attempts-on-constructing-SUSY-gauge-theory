import ActualFrameExpSmooth432
import ActualPhysicalStationaryFrame432
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Literal finite frame paths, complete actual pair objective,
and completed Y all smooth. Entrywise finite matrix multiplication
is used throughout, not an assumed differentiability of a fitted
predictor row. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actualFrameMatrixEntrySmooth432 {f:E→Mat2}
    (hf:ContDiff ℝ ⊤ f)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun x=>f x i j):=
  (contDiff_apply_apply i j).comp hf

theorem actualFrameMatrixMulSmooth432 {f g:E→Mat2}
    (hf:ContDiff ℝ ⊤ f)(hg:ContDiff ℝ ⊤ g):
    ContDiff ℝ ⊤ (fun x=>f x*g x):=by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [Matrix.mul_apply]
  apply ContDiff.sum
  intro k hk
  exact (actualFrameMatrixEntrySmooth432 hf i k).mul
    (actualFrameMatrixEntrySmooth432 hg k j)

theorem actualFrameTraceRealSmooth432 {f:E→Mat2}(hf:ContDiff ℝ ⊤ f):
    ContDiff ℝ ⊤ (fun x=>traceReal (f x)):=by
  unfold traceReal Matrix.trace
  apply Complex.reCLM.contDiff.comp
  apply ContDiff.sum
  intro i hi
  exact actualFrameMatrixEntrySmooth432 hf i i

variable {n:ℕ}[NeZero n]

theorem actualFrameStepSmooth432 (Ubar:Config n)(x:Site n)(s:Step):
    ContDiff ℝ ⊤ (fun a:ActualFrameInput n=>actualFrameStepMatrix Ubar a x s):=by
  rcases s with i|i
  · unfold actualFrameStepMatrix
    apply actualFrameMatrixMulSmooth432 _ contDiff_const
    apply actualFrameExpSmooth432.comp
    apply contDiff_pi.mpr
    intro c
    exact contDiff_apply _
  · unfold actualFrameStepMatrix
    apply actualFrameMatrixMulSmooth432 contDiff_const
    apply actualFrameExpSmooth432.comp
    apply contDiff_pi.mpr
    intro c
    exact (contDiff_apply _).neg

theorem actualFramePathSmooth432 (Ubar:Config n)(x:Site n)(p:List Step):
    ContDiff ℝ ⊤ (fun a:ActualFrameInput n=>actualFramePathMatrix Ubar a x p):=by
  induction p generalizing x with
  | nil=>simpa [actualFramePathMatrix] using
      (contDiff_const (c:=(1:Mat2)))
  | cons s p ih=>
    exact actualFrameMatrixMulSmooth432 (actualFrameStepSmooth432 Ubar x s)
      (ih (stepEnd x s))

variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

theorem actualFramePairSmooth432 (Ubar:Config n)(W:ActualFramePairRoutes n I J)
    (x u:I)(o:J):
    ContDiff ℝ ⊤ (fun a:ActualFrameInput n=>actualFramePairMatrix Ubar W a x u o):=by
  unfold actualFramePairMatrix
  exact actualFrameMatrixMulSmooth432
    (actualFrameMatrixMulSmooth432 (actualFramePathSmooth432 Ubar _ _)
      (actualFramePathSmooth432 Ubar _ _)) (actualFramePathSmooth432 Ubar _ _)

/-- Joint actual complete-pair scalar is smooth in the literal
physical input and completed frame coordinates. This is the actual
objective used by the fderiv in actualFrameY. -/
theorem actualFrameObjectiveSmooth432 (Ubar:Config n)(W:ActualFramePairRoutes n I J):
    ContDiff ℝ ⊤ (Function.uncurry (actualFrameObjective Ubar W)):=by
  unfold Function.uncurry actualFrameObjective
  apply contDiff_const.mul
  apply ContDiff.sum
  intro x hx
  apply ContDiff.sum
  intro u hu
  apply ContDiff.sum
  intro o ho
  apply contDiff_const.mul
  apply contDiff_const.sub
  apply contDiff_const.mul
  apply actualFrameTraceRealSmooth432
  apply actualFrameMatrixMulSmooth432
  · apply actualFrameMatrixMulSmooth432
    · apply actualFrameExpSmooth432.comp
      apply contDiff_pi.mpr
      intro c
      exact (contDiff_apply _).comp contDiff_snd
    · exact (actualFramePairSmooth432 Ubar W x u o).comp contDiff_fst
  · apply actualFrameExpSmooth432.comp
    apply contDiff_pi.mpr
    intro c
    exact ((contDiff_apply _).comp contDiff_snd).neg

/-- The completed frame gradient is itself smooth by the actual
joint objective fderiv, not by an independent derivative bank. -/
theorem actualFrameGradientSmooth432 (Ubar:Config n)(W:ActualFramePairRoutes n I J):
    ContDiff ℝ ⊤ (Function.uncurry (actualFrameGradient Ubar W)):=by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ ⊤ (fun p:ActualFrameInput n×FrameVec I=>
    fderiv ℝ (fun z'=>actualFrameObjective Ubar W p.1 z') p.2 (Pi.single i 1))
  have h:ContDiff ℝ ⊤
      (Function.uncurry (fun (p:ActualFrameInput n×FrameVec I) z'=>
        actualFrameObjective Ubar W p.1 z')):=
    (actualFrameObjectiveSmooth432 Ubar W).comp
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact h.fderiv_apply contDiff_snd contDiff_const (by simp)

/-- Complete actual projected Y, including mean completion, smooth. -/
theorem actualFrameYSmooth432 (Ubar:Config n)(W:ActualFramePairRoutes n I J):
    ContDiff ℝ ⊤ (Function.uncurry (actualFrameY Ubar W)):=by
  have hP:ContDiff ℝ ⊤ (fun z:FrameVec I=>(frameP:Matrix (FrameSlot I) (FrameSlot I) ℝ)*ᵥz):=by
    apply contDiff_pi.mpr
    intro i
    unfold Matrix.mulVec dotProduct
    apply ContDiff.sum
    intro j hj
    exact contDiff_const.mul (contDiff_apply j)
  have hG:ContDiff ℝ ⊤ (fun p:ActualFrameInput n×FrameVec I=>
      actualFrameGradient Ubar W p.1 (frameP *ᵥ p.2)):=
    (actualFrameGradientSmooth432 Ubar W).comp
      (contDiff_fst.prodMk (hP.comp contDiff_snd))
  have hM:ContDiff ℝ ⊤ (fun z:FrameVec I=>(1-frameP:Matrix (FrameSlot I) (FrameSlot I) ℝ)*ᵥz):=by
    apply contDiff_pi.mpr
    intro i
    unfold Matrix.mulVec dotProduct
    apply ContDiff.sum
    intro j hj
    exact contDiff_const.mul (contDiff_apply j)
  exact (contDiff_const.smul (hP.comp hG)).add (hM.comp contDiff_snd)

theorem actualFrameYInputDifferentiable432 (Ubar:Config n)(W:ActualFramePairRoutes n I J)
    (z:FrameVec I):
    DifferentiableAt ℝ (fun a=>actualFrameY Ubar W a z) 0:=
  ((actualFrameYSmooth432 Ubar W).comp (contDiff_id.prodMk contDiff_const)).differentiable
    (by simp) 0

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFrameObjectiveSmooth432
#print axioms Step17Source.Occupied.HardTwo.actualFrameYInputDifferentiable432
