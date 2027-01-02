import ActualOldNativeDirectSignedWordExpSmooth432
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Basis
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {n:ℕ}[NeZero n]
local notation "E" => (Link n × Fin 3 → ℝ)
local notation "Uexp" => (fun (v:E) (e:Link n) => actualFrameExpGroup (fun c => v (e,c)))
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
theorem actualOldNativeDirectMatOpSmoothOfEntry432
    {X:Type}[NormedAddCommGroup X][NormedSpace ℝ X](A:X→Mat2)
    (hA:∀i j,ContDiff ℝ ⊤ (fun x=>A x i j)):
    ContDiff ℝ ⊤ A:=by
  have h:(fun x=>∑i:Fin 2,∑j:Fin 2,A x i j • Matrix.single i j (1:ℂ))=A:=by
    funext x
    conv_rhs => rw [Matrix.matrix_eq_sum_single (A x)]
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [←h]
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (hA i j).smul contDiff_const
theorem actualOldNativeDirectSignedWordExpOpSmooth432(x:Site n)(p:List Step):
    ContDiff ℝ ⊤ (fun v:E=>fundamental (signedTransport (Uexp v) x p)):=by
  apply actualOldNativeDirectMatOpSmoothOfEntry432
  exact actualOldNativeDirectSignedWordExpSmooth432 x p
theorem actualOldNativeDirectSignedStepExpOpSmooth432(x:Site n)(s:Step):
    ContDiff ℝ ⊤ (fun v:E=>fundamental (stepUnit (Uexp v) x s)):=by
  apply actualOldNativeDirectMatOpSmoothOfEntry432
  exact actualOldNativeDirectSignedStepExpSmooth432 x s
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectSignedWordExpOpSmooth432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectSignedStepExpOpSmooth432
