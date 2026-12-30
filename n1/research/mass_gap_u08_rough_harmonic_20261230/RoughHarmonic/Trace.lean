import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four factors of the mixed determinant trace

We use fourth powers throughout. All matrix products, including the two
cyclic permutations below, are in the original complex space.
-/
open Matrix
open scoped Matrix
namespace RoughHarmonic
noncomputable section
variable {I : Type*} [Fintype I]

/-- The squared Hilbert–Schmidt norm for counting measure. -/
def hs (A : Matrix I I ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

/-- Fourth power of the Schatten four-norm. -/
def fourth (A : Matrix I I ℂ) : ℝ := hs (A * Aᴴ)

theorem hs_nonneg (A : Matrix I I ℂ) : 0 ≤ hs A := by
  unfold hs
  positivity

theorem fourth_nonneg (A : Matrix I I ℂ) : 0 ≤ fourth A :=
  hs_nonneg _

theorem trace_adjoint (A : Matrix I I ℂ) : trace (A * Aᴴ) = (hs A : ℂ) := by
  simp [trace, hs, Matrix.mul_apply, Complex.star_def, Complex.mul_conj, Complex.sq_norm]

theorem fourth_adjoint (A : Matrix I I ℂ) : fourth Aᴴ = fourth A := by
  apply Complex.ofReal_injective
  unfold fourth
  rw [← trace_adjoint, ← trace_adjoint]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm Aᴴ]
  simp only [Matrix.mul_assoc]

theorem trace_two (A B : Matrix I I ℂ) :
    ‖trace (A * B)‖ ^ 2 ≤ hs A * hs B := by
  have ht : trace (A * B) = ∑ ij : I × I, A ij.1 ij.2 * B ij.2 ij.1 := by
    simp [Fintype.sum_prod_type, trace, Matrix.mul_apply]
  rw [ht]
  apply (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le Finset.univ (fun ij : I × I => A ij.1 ij.2 * B ij.2 ij.1)) 2).trans
  simp only [norm_mul]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x : I × I => ‖A x.1 x.2‖) (fun x => ‖B x.2 x.1‖)
  have hb : (∑ ij : I × I, ‖B ij.2 ij.1‖ ^ 2) = hs B := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [hb, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [Fintype.sum_prod_type]
  exact h

theorem hs_product (A B : Matrix I I ℂ) :
    hs (A * B) ^ 2 ≤ fourth A * fourth B := by
  have h : trace (Aᴴ * A * (B * Bᴴ)) = ((hs (A * B)) : ℂ) := by
    rw [← trace_adjoint, conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm Aᴴ]
    simp only [Matrix.mul_assoc]
  have hcs := trace_two (Aᴴ * A) (B * Bᴴ)
  rw [h, Complex.norm_real, Real.norm_of_nonneg (hs_nonneg _)] at hcs
  rw [← fourth_adjoint A]
  simp only [fourth, conjTranspose_conjTranspose]
  exact hcs

/-- Four noncommuting factors. No matrix dimension appears. -/
theorem trace_four (A B C D : Matrix I I ℂ) :
    ‖trace (A * B * C * D)‖ ^ 4 ≤ fourth A * fourth B * (fourth C * fourth D) := by
  rw [Matrix.mul_assoc (A * B) C D, show 4 = 2 * 2 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (trace_two (A * B) (C * D)) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul (hs_product _ _) (hs_product _ _) (sq_nonneg _)
    (mul_nonneg (fourth_nonneg _) (fourth_nonneg _))

end
end RoughHarmonic

#print axioms RoughHarmonic.hs_nonneg
#print axioms RoughHarmonic.fourth_nonneg
#print axioms RoughHarmonic.trace_adjoint
#print axioms RoughHarmonic.fourth_adjoint
#print axioms RoughHarmonic.trace_two
#print axioms RoughHarmonic.hs_product
#print axioms RoughHarmonic.trace_four
