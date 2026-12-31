import ThermalWords.Euclidean

/-! A pair of operators with unit sum of column squares gives a contraction. The norm is the complex Euclidean operator norm. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open ThermalWords
open scoped InnerProductSpace Matrix Matrix.L2OpNorm
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℂ}

theorem product_apply (A B : Matrix I I ℂ) (x : EuclideanSpace ℂ I) :
    Matrix.toEuclideanLin (A*B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  simp [Matrix.toEuclideanLin_apply,Matrix.mulVec_mulVec]

theorem unit_apply (x : EuclideanSpace ℂ I) :
    Matrix.toEuclideanLin (1 : Matrix I I ℂ) x = x := by
  simp [Matrix.toEuclideanLin_apply]

theorem norm_euclidean (A : Matrix I I ℂ) (x : EuclideanSpace ℂ I) :
    ⟪x,Matrix.toEuclideanLin (star A * A) x⟫_ℂ = (‖Matrix.toEuclideanLin A x‖:ℂ)^2 := by
  rw [product_apply,Matrix.star_eq_conjTranspose,Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  rfl

theorem contract_of_pair (h : star A*A + star B*B = 1) : ‖A‖ ≤ 1 := by
  refine op_bound (by norm_num) (fun x => ?_)
  have e := congrArg (fun M => ⟪x,Matrix.toEuclideanLin M x⟫_ℂ) h
  simp only [map_add,LinearMap.add_apply,inner_add_right,norm_euclidean,
    unit_apply,inner_self_eq_norm_sq_to_K] at e
  have r : ‖Matrix.toEuclideanLin A x‖^2 + ‖Matrix.toEuclideanLin B x‖^2 = ‖x‖^2 := by
    apply Complex.ofReal_injective
    push_cast
    exact e
  rw [one_mul]
  nlinarith [norm_nonneg x,sq_nonneg ‖Matrix.toEuclideanLin B x‖]

#print axioms BoundaryWords.product_apply
#print axioms BoundaryWords.unit_apply
#print axioms BoundaryWords.norm_euclidean
#print axioms BoundaryWords.contract_of_pair

end BoundaryWords
end
