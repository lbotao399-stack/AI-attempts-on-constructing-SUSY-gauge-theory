import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic

/-! The fundamental two-by-two charge conjugation is an inner automorphism.
The native Toron.corner identifies every actual SU(2) matrix with the row
form used below. No approximate conjugation statement is used. -/
open Matrix
open scoped Matrix

theorem su2_echo_inner_matrix (a b : ℂ) :
    (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) ℂ) *
    !![a,b;-star b,star a] * !![0,-1;1,0] =
    !![star a,star b;-b,a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

#print axioms su2_echo_inner_matrix
