import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
open Complex Matrix
open scoped Matrix BigOperators
noncomputable section
namespace ActualRetainedHighStencilColor432
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
def sig : Fin 3 → Mat2 := ![!![0,1;1,0],!![0,-I;I,0],!![1,0;0,-1]]
def T (a : Fin 3) : Mat2 := ((-I/2):ℂ) • sig a
def color (c : Fin 3) (A : Mat2) : ℝ := (Matrix.trace ((I • sig c)*A)).re
theorem comm01 : T 0*T 1 - T 1*T 0 = T 2 := by
  have hs : sig (2 : Fin 3) = !![1,0;0,-1] := rfl
  ext i j
  simp only [T,hs]
  fin_cases i <;> fin_cases j <;>
    norm_num [sig,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I] <;> ring_nf <;> simp [div_eq_mul_inv] <;> ring
theorem extract_basis (a c : Fin 3) : color c (T a) = if a=c then (1:ℝ) else 0 := by
  fin_cases a <;> fin_cases c <;>
    norm_num [color,T,sig,Matrix.mul_apply,Matrix.trace,Fin.sum_univ_two,Complex.I_mul_I]
theorem selected_high_nonzero :
    color 2 (T 0*T 1-T 1*T 0)=1 := by rw [comm01,extract_basis]; simp
end ActualRetainedHighStencilColor432
end
#print axioms ActualRetainedHighStencilColor432.comm01
#print axioms ActualRetainedHighStencilColor432.extract_basis
#print axioms ActualRetainedHighStencilColor432.selected_high_nonzero
