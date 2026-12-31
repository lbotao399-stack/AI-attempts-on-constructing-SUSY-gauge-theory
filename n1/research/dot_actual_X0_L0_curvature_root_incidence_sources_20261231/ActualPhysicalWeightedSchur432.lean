import ActualOrdinaryPhysicalX0CountNormalization432
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite positive majorant Schur client for actual path-labelled
rows. The actual X0 occurrence estimates supply R and C; this
client never infers a pre-sum price from a signed final norm. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix

theorem actualPhysicalWeightedSchurSquare432 {I J:Type}[Fintype I][Fintype J]
    (A:Matrix I J ℂ)(B:Matrix I J ℝ)(R C:ℝ)
    (hR:0≤R)(hC:0≤C)(hA:∀i j,‖A i j‖≤B i j)
    (hrow:∀i,∑j:J,B i j≤R)(hcol:∀j,∑i:I,B i j≤C)(u:J→ℂ):
    (∑i:I,‖(A.mulVec u) i‖^2)≤R*C*∑j:J,‖u j‖^2:=by
  have hB:∀i j,0≤B i j:=fun i j=>(norm_nonneg _).trans (hA i j)
  have hr(i:I):‖(A.mulVec u) i‖^2≤R*(∑j:J,B i j*‖u j‖^2):=by
    unfold Matrix.mulVec dotProduct
    have h1:‖∑j:J,A i j*u j‖≤∑j:J,B i j*‖u j‖:=by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _)
    have h2:(∑j:J,B i j*‖u j‖)^2≤
        (∑j:J,B i j)*(∑j:J,B i j*‖u j‖^2):=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun j _=>hB i j) (fun j _=>by positivity)
        (fun j _=>by ring_nf)
    exact ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2).trans
      (mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg (fun j _=>by positivity)))
  calc
    _≤∑i:I,R*(∑j:J,B i j*‖u j‖^2):=Finset.sum_le_sum (fun i _=>hr i)
    _=R*∑j:J,(∑i:I,B i j)*‖u j‖^2:=by
      rw [←Finset.mul_sum,Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _≤R*(∑j:J,C*‖u j‖^2):=by
      apply mul_le_mul_of_nonneg_left _ hR
      exact Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _))
    _=_:=by rw [←Finset.mul_sum];ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalWeightedSchurSquare432
