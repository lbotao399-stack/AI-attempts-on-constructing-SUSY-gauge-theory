import ActualOldFrameExpSmooth432
import ActualOldFrameObjectiveGauge432
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp

/-! Literal original finite frame path, pair and objective are
smooth in actual real frame/input coordinates with fixed physical
background. Entrywise proof in ℂ/ℝ avoids matrix norm choices. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
variable {I:Type}[Fintype I]
open XuGap.ActualFrameCompletedProjector851
local notation "E"=>ActualFrameInput n × FrameVec I

theorem actualOldMatrixEntryProductSmooth432
    {X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
    (A B:X→Mat2)
    (hA:∀i j,ContDiff ℝ ⊤ (fun x=>A x i j))
    (hB:∀i j,ContDiff ℝ ⊤ (fun x=>B x i j))(i j:Fin 2):
    ContDiff ℝ ⊤ (fun x=>(A x*B x) i j):=by
  simp only [Matrix.mul_apply]
  apply ContDiff.sum
  intro k _
  exact (hA i k).mul (hB k j)

theorem actualOldFrameStepEntrySmooth432(U:Config n)(x:Site n)(s:Step)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun p:E=>actualFrameStepMatrix U p.1 x s i j):=by
  cases s with
  | inl k=>
    change ContDiff ℝ ⊤ (fun p:E=>(actualFrameExp (fun c=>p.1 ((x,k),c))*fundamental (U (x,k))) i j)
    apply actualOldMatrixEntryProductSmooth432
    · intro i j
      have h:ContDiff ℝ ⊤ (fun p:E=>fun c:Fin 3=>p.1 ((x,k),c)):=by fun_prop
      exact (actualFrameExpEntrySmooth432 i j).comp h
    · intro i j
      exact contDiff_const
  | inr k=>
    change ContDiff ℝ ⊤ (fun p:E=>(fundamental (U (retreat x k,k))⁻¹*
      actualFrameExp (fun c=>-p.1 ((retreat x k,k),c))) i j)
    apply actualOldMatrixEntryProductSmooth432
    · intro i j
      exact contDiff_const
    · intro i j
      have h:ContDiff ℝ ⊤ (fun p:E=>fun c:Fin 3=>-p.1 ((retreat x k,k),c)):=by fun_prop
      exact (actualFrameExpEntrySmooth432 i j).comp h

theorem actualOldFramePathEntrySmooth432(U:Config n)(x:Site n)(p:List Step)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun az:E=>actualFramePathMatrix U az.1 x p i j):=by
  induction p generalizing x i j with
  | nil=>exact contDiff_const
  | cons s p ih=>
    simp only [actualFramePathMatrix]
    apply actualOldMatrixEntryProductSmooth432
    · intro i j
      exact actualOldFrameStepEntrySmooth432 U x s i j
    · intro i j
      exact ih (stepEnd x s) i j

variable {J:Type}[Fintype J]
open XuGap.ActualPhysicalFlatSymbolEntry851

theorem actualOldFramePairEntrySmooth432(U:Config n)(W:ActualFramePairRoutes n I J)
    (x u:I)(o:J)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun az:E=>actualFramePairMatrix U W az.1 x u o i j):=by
  unfold actualFramePairMatrix
  apply actualOldMatrixEntryProductSmooth432
  · intro i j
    apply actualOldMatrixEntryProductSmooth432
    · intro i j
      exact actualOldFramePathEntrySmooth432 U W.root (W.preliminary x) i j
    · intro i j
      exact actualOldFramePathEntrySmooth432 U (W.site x) (W.pair x u o) i j
  · intro i j
    exact actualOldFramePathEntrySmooth432 U (endSigned W.root (W.preliminary u)) (reverseGaugeRoute (W.preliminary u)) i j

theorem actualOldFrameResidualEntrySmooth432(U:Config n)(W:ActualFramePairRoutes n I J)
    (x u:I)(o:J)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun az:E=>(actualFrameExp (fun c=>az.2 (x,c))*
      actualFramePairMatrix U W az.1 x u o*actualFrameExp (fun c=>-az.2 (u,c))) i j):=by
  apply actualOldMatrixEntryProductSmooth432
  · intro i j
    apply actualOldMatrixEntryProductSmooth432
    · intro i j
      have h:ContDiff ℝ ⊤ (fun p:E=>fun c:Fin 3=>p.2 (x,c)):=by fun_prop
      exact (actualFrameExpEntrySmooth432 i j).comp h
    · intro i j
      exact actualOldFramePairEntrySmooth432 U W x u o i j
  · intro i j
    have h:ContDiff ℝ ⊤ (fun p:E=>fun c:Fin 3=>-p.2 (u,c)):=by fun_prop
    exact (actualFrameExpEntrySmooth432 i j).comp h

theorem actualOldFrameObjectiveSmooth432(U:Config n)(W:ActualFramePairRoutes n I J):
    ContDiff ℝ ⊤ (fun az:E=>actualFrameObjective U W az.1 az.2):=by
  unfold actualFrameObjective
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
      (actualFrameExp (fun c=>az.2 (x,c))*actualFramePairMatrix U W az.1 x u o*
        actualFrameExp (fun c=>-az.2 (u,c))) i i):=by
    apply ContDiff.sum
    intro i _
    exact actualOldFrameResidualEntrySmooth432 U W x u o i i
  exact Complex.reCLM.contDiff.comp hh

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFrameObjectiveSmooth432
