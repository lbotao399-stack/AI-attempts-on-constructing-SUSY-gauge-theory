import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Operator norm and Hilbert-Schmidt size with counting measure. -/
noncomputable section
namespace PairObserver
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm
variable {ι α : Type} [Fintype ι] [Fintype α]

def size (A : Matrix α ι ℂ) : ℝ := (trace (A * Aᴴ)).re

theorem size_entries (A : Matrix α ι ℂ) :
    size A = ∑ i, ∑ j, ‖A i j‖^2 := by
  simp only [size, trace, diag_apply, mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem size_nonneg (A : Matrix α ι ℂ) : 0 ≤ size A := by
  rw [size_entries]
  positivity

theorem size_adjoint (A : Matrix α ι ℂ) : size Aᴴ = size A := by
  rw [size, conjTranspose_conjTranspose, trace_mul_comm]
  rfl

variable [DecidableEq ι]

theorem vector_bound (A : Matrix α ι ℂ) (x : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanLin A x‖^2 ≤ size A * ‖x‖^2 := by
  rw [size_entries, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  change ‖∑ j, A i j * x j‖^2 ≤ _
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => ‖A i j‖) (fun j => ‖x j‖))
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  simpa only [norm_mul] using norm_sum_le Finset.univ (fun j => A i j * x j)

theorem op_bound (A : Matrix α ι ℂ) : ‖A‖^2 ≤ size A := by
  have h : ‖A‖ ≤ Real.sqrt (size A) := by
    rw [l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    change ‖Matrix.toEuclideanLin A x‖ ≤ _
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (size_nonneg _)]
    exact vector_bound A x
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
    (Real.sq_sqrt (size_nonneg _))

#print axioms PairObserver.size
#print axioms PairObserver.size_entries
#print axioms PairObserver.size_nonneg
#print axioms PairObserver.size_adjoint
#print axioms PairObserver.vector_bound
#print axioms PairObserver.op_bound

end PairObserver
end
