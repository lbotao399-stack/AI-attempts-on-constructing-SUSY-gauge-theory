import ActualOldNativeFirstW1CoarseBandPureWeak432
import ActualOldFrameExpSmooth432
import ActualFrameExpScalarAndChord432
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
local notation "E" => (Link n × Fin 3 → ℝ)
local notation "Uexp" => (fun (v:E) (e:Link n) => actualFrameExpGroup (fun c => v (e,c)))
omit [NeZero n] in
theorem actualOldNativeDirectMatProductSmooth432
    (A B:E→Mat2)
    (hA:∀i j,ContDiff ℝ ⊤ (fun x=>A x i j))
    (hB:∀i j,ContDiff ℝ ⊤ (fun x=>B x i j))(i j:Fin 2):
    ContDiff ℝ ⊤ (fun x=>(A x*B x) i j):=by
  simp only [Matrix.mul_apply]
  apply ContDiff.sum
  intro k _
  exact (hA i k).mul (hB k j)
theorem actualOldNativeDirectSignedStepExpSmooth432(x:Site n)(s:Step)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun v:E=>fundamental (stepUnit (Uexp v) x s) i j):=by
  cases s with
  | inl k =>
    simp only [stepUnit,actualFrameExpGroupMatrix]
    apply (actualFrameExpEntrySmooth432 i j).comp
    fun_prop
  | inr k =>
    simp only [stepUnit,fund_inv,actualFrameExpGroupMatrix,Matrix.star_apply]
    apply Complex.conjCLE.contDiff.comp
    apply (actualFrameExpEntrySmooth432 j i).comp
    fun_prop
theorem actualOldNativeDirectSignedWordExpSmooth432(x:Site n)(p:List Step)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun v:E=>fundamental (signedTransport (Uexp v) x p) i j):=by
  induction p generalizing x i j with
  | nil => exact contDiff_const
  | cons s p ih =>
    simp only [signedTransport,fund_mul]
    apply actualOldNativeDirectMatProductSmooth432
    · exact actualOldNativeDirectSignedStepExpSmooth432 x s
    · exact ih (stepEnd x s)
theorem actualOldNativeDirectAdjointWordExpSmooth432(x:Site n)(p:List Step)(a b:Fin 3):
    ContDiff ℝ ⊤ (fun v:E=>actualOldNativeAdjointBlock432 (signedTransport (Uexp v) x p) a b):=by
  unfold actualOldNativeAdjointBlock432 adjColor
  apply Complex.ofRealCLM.contDiff.comp
  apply ContDiff.mul contDiff_const
  unfold traceReal Matrix.trace
  change ContDiff ℝ ⊤ (Complex.reCLM ∘ (fun v:E=>∑i:Fin 2,
    (colorBasis a * fundamental (signedTransport (Uexp v) x p) * colorBasis b *
      star (fundamental (signedTransport (Uexp v) x p))) i i))
  apply Complex.reCLM.contDiff.comp
  apply ContDiff.sum
  intro i _
  apply actualOldNativeDirectMatProductSmooth432
  · intro i j
    apply actualOldNativeDirectMatProductSmooth432
    · intro i j
      apply actualOldNativeDirectMatProductSmooth432
      · exact fun _ _=>contDiff_const
      · exact actualOldNativeDirectSignedWordExpSmooth432 x p
    · exact fun _ _=>contDiff_const
  · intro i j
    simp only [Matrix.star_apply]
    exact Complex.conjCLE.contDiff.comp (actualOldNativeDirectSignedWordExpSmooth432 x p j i)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectSignedWordExpSmooth432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectAdjointWordExpSmooth432
