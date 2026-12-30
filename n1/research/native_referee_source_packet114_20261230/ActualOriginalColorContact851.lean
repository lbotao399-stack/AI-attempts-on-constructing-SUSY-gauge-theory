import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

namespace ActualOriginalColorContact851
open Matrix Complex
open scoped Matrix

noncomputable def adjointColorEntry (T : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (a b c : Fin 3) : ℂ :=
  -2 * Matrix.trace (T b * (T a * T c - T c * T a))

theorem repeatedGeneratorZero (T : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (a c : Fin 3) :
    adjointColorEntry T a a c = 0 := by
  unfold adjointColorEntry
  rw [mul_sub, Matrix.trace_sub]
  have h : Matrix.trace (T a * (T a * T c)) =
      Matrix.trace (T a * (T c * T a)) := by
    calc
      Matrix.trace (T a * (T a * T c)) = Matrix.trace ((T a * T c) * T a) :=
        Matrix.trace_mul_comm _ _
      _ = _ := by rw [mul_assoc]
  rw [h, sub_self,mul_zero]

theorem sameColorTraceTermZero (T : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 3) :
    adjointColorEntry T a b b = 0 := by
  unfold adjointColorEntry
  rw [mul_sub, Matrix.trace_sub]
  have h : Matrix.trace (T b * (T a * T b)) =
      Matrix.trace (T b * (T b * T a)) := by
    rw [← mul_assoc (T b) (T a) (T b)]
    rw [Matrix.trace_mul_comm (T b * T a) (T b)]
  rw [h,sub_self,mul_zero]

theorem colorTraceZero (T : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 3) :
    Matrix.trace (fun b c => adjointColorEntry T a b c) = 0 := by
  simp [Matrix.trace, Matrix.diag, sameColorTraceTermZero]
end ActualOriginalColorContact851
#print axioms ActualOriginalColorContact851.repeatedGeneratorZero
#print axioms ActualOriginalColorContact851.sameColorTraceTermZero
#print axioms ActualOriginalColorContact851.colorTraceZero
