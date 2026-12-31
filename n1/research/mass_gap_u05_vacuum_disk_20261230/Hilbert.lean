import BoundaryWords.Orthogonal

/-! Squared Hilbert–Schmidt norm with an explicit trace and column formula for the operator norm estimate. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexConjugate
variable {I : Type} [Fintype I] {A B : Matrix I I ℂ}

def squareSum (A : Matrix I I ℂ) := (star A*A).trace.re

theorem gram_entry (A : Matrix I I ℂ) (i : I) :
    ((star A*A) i i).re = ∑ j, ‖A j i‖^2 := by
  rw [Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.star_apply,Complex.star_def,mul_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_re]

theorem squareSum_entries (A : Matrix I I ℂ) :
    squareSum A = ∑ i, ∑ j, ‖A j i‖^2 := by
  simp only [squareSum,Matrix.trace,Matrix.diag_apply,Complex.re_sum,gram_entry]

theorem squareSum_nn (A : Matrix I I ℂ) : 0 ≤ squareSum A := by
  rw [squareSum_entries]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem squareSum_star (A : Matrix I I ℂ) : squareSum (star A) = squareSum A := by
  rw [squareSum,star_star,Matrix.trace_mul_comm]
  rfl

def hilbertColumn (A : Matrix I I ℂ) (j : I) : EuclideanSpace ℂ I :=
  (EuclideanSpace.equiv I ℂ).symm (fun i => A i j)

theorem column_sq (A : Matrix I I ℂ) (j : I) :
    ‖hilbertColumn A j‖^2 = ∑ i, ‖A i j‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

#print axioms SeaDisk.squareSum
#print axioms SeaDisk.gram_entry
#print axioms SeaDisk.squareSum_entries
#print axioms SeaDisk.squareSum_nn
#print axioms SeaDisk.squareSum_star
#print axioms SeaDisk.hilbertColumn
#print axioms SeaDisk.column_sq

end SeaDisk
end
