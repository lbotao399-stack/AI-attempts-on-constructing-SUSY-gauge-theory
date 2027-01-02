import ActualCorrectedBandPathEnvelopeJan02
import ActualCorrectedMeasuredGraphPathEnvelopeJan02
import ActualCorrectedSelectedPostGraphPricesJan02
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A genuine entrywise envelope of one actual numbered color
block bounds its operator norm by the sum of its nine entries.
No signed sum over *path* labels enters the price. -/
namespace Step17Source.Occupied.Marked
open scoped Matrix Matrix.Norms.L2Operator BigOperators
open Matrix
noncomputable section

theorem actualColorOperatorEntrySumJan02(A:ActualColorBlock):
    ‖A‖≤∑i:Fin 3,∑j:Fin 3,‖A i j‖:=by
  rw [←Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound
  · positivity
  · intro x
    let y:=Matrix.toEuclideanCLM A x
    have hcoord:∀j:Fin 3,‖x j‖≤‖x‖:=by
      intro j
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (fun i _=>sq_nonneg ‖x i‖) (Finset.mem_univ j)
    have h1:‖y‖≤∑i:Fin 3,‖y i‖:=by
      apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _=>norm_nonneg _)).mp
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _=>norm_nonneg _)
    have hrow:∀i:Fin 3,‖y i‖≤(∑j:Fin 3,‖A i j‖)*‖x‖:=by
      intro i
      change ‖∑j:Fin 3,A i j*x j‖≤_
      refine (norm_sum_le _ _).trans ?_
      simp_rw [norm_mul]
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hcoord j) (norm_nonneg _))
    exact h1.trans ((Finset.sum_le_sum (fun i _=>hrow i)).trans_eq
      (by rw [Finset.sum_mul]))

variable {I J Read:Type}
def actualColorEnvelopeEntryMajorantJan02(A P:ActualCountableColorPath I J Read)
    (shape:∀i j,A.Path i j≃P.Path i j)
    (h:∀i j p c d,‖A.coeff i j p c d‖≤‖P.coeff i j (shape i j p) c d‖):
    ActualColorLabelMajorantJan02 A where
  price i j p:=∑c:Fin 3,∑d:Fin 3,‖P.coeff i j (shape i j p) c d‖
  nonneg _ _ _:=by positivity
  bound i j p:=(actualColorOperatorEntrySumJan02 (A.coeff i j p)).trans
    (Finset.sum_le_sum (fun c _=>Finset.sum_le_sum (fun d _=>h i j p c d)))

end
end Step17Source.Occupied.Marked
