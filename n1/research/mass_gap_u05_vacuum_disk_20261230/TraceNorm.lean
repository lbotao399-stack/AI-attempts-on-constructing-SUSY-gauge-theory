import SeaDisk.Hilbert

/-! A dimension-independent estimate on the anti-Hermitian part of a matrix product. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexConjugate
variable {I : Type} [Fintype I] {A B : Matrix I I ℂ}

theorem squareSum_parallelogram (A B : Matrix I I ℂ) :
    squareSum (A+B) + squareSum (A-B) = 2*(squareSum A+squareSum B) := by
  simp only [squareSum,star_add,star_sub,add_mul,sub_mul,mul_add,mul_sub,Matrix.trace_add,
    Matrix.trace_sub,Complex.add_re,Complex.sub_re]
  ring

theorem skew_sum (A : Matrix I I ℂ) : squareSum (A-star A) ≤ 4*squareSum A := by
  have t := squareSum_parallelogram A (star A)
  rw [squareSum_star] at t
  linarith [squareSum_nn (A+star A)]

theorem squareSum_unitary [DecidableEq I] (u : star A * A = 1) (B : Matrix I I ℂ) :
    squareSum (A*B) = squareSum B := by
  rw [squareSum,star_mul,← mul_assoc _ A, mul_assoc _ (star A),u,mul_one]
  rfl

theorem column_product [DecidableEq I] (A B : Matrix I I ℂ) (j : I) :
    ‖hilbertColumn (A*B) j‖ ≤ ‖A‖ * ‖hilbertColumn B j‖ := by
  exact Matrix.l2_opNorm_mulVec A (hilbertColumn B j)

theorem squareSum_product [DecidableEq I] (A B : Matrix I I ℂ) :
    squareSum (A*B) ≤ ‖A‖^2 * squareSum B := by
  rw [squareSum_entries,squareSum_entries,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← column_sq,← column_sq,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (column_product A B i) 2

#print axioms SeaDisk.squareSum_parallelogram
#print axioms SeaDisk.skew_sum
#print axioms SeaDisk.squareSum_unitary
#print axioms SeaDisk.column_product
#print axioms SeaDisk.squareSum_product

end SeaDisk
end
