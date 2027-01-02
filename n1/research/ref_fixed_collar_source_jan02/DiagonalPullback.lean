import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Data.Complex.Basic

open Matrix
open scoped Matrix

section
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (z : I → ℂ) (hz : ∀ i,z i*z i=1)

include hz in
theorem diag_involutive : Matrix.diagonal z * Matrix.diagonal z = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst j; simp [hz]
  · simp [h]

theorem exact_entrywise_pullback (A : Matrix I I ℂ) (i j : I) :
    (Matrix.diagonal z * A * Matrix.diagonal z) i j = z i * A i j * z j := by
  simp [Matrix.mul_diagonal,Matrix.diagonal_mul]

include hz in
theorem diag_pullback_mul (A B : Matrix I I ℂ) :
    (Matrix.diagonal z * A * Matrix.diagonal z) *
      (Matrix.diagonal z * B * Matrix.diagonal z) =
    Matrix.diagonal z * (A*B) * Matrix.diagonal z := by
  calc
    _ = (Matrix.diagonal z * A) *
        ((Matrix.diagonal z * Matrix.diagonal z) * B) * Matrix.diagonal z := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [diag_involutive z hz,Matrix.one_mul,Matrix.mul_assoc (Matrix.diagonal z) A B]


end

#print axioms diag_involutive
#print axioms exact_entrywise_pullback
#print axioms diag_pullback_mul
