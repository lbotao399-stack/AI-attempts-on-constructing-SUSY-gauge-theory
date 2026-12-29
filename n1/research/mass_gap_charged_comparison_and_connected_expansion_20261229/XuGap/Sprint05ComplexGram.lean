import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Complex.Basic

/-! Complex Gram inequality, allowing repeated sites and linearly dependent lists. -/
open Module Finset
open scoped ComplexInnerProductSpace Matrix

namespace XuGap.Sprint05

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem coordinate_det_bound [FiniteDimensional ℂ E] (b : OrthonormalBasis (Fin n) ℂ E)
    (w : Fin n → E) : ‖b.toBasis.det w‖ ≤ ∏ i, ‖w i‖ := by
  have h : finrank ℂ E = Fintype.card (Fin n) := finrank_eq_card_basis b.toBasis
  let c := gramSchmidtOrthonormalBasis h w
  have heq : b.toBasis.det w = b.toBasis.det c * c.toBasis.det w := by
    simp only [Basis.det_apply, ← Matrix.det_mul]
    exact congrArg Matrix.det (Basis.toMatrix_mul_toMatrix b.toBasis c.toBasis w).symm
  have hd : c.toBasis.det w = ∏ i, ⟪c i, w i⟫ := gramSchmidtOrthonormalBasis_det h w
  rw [heq, norm_mul, b.det_to_matrix_orthonormalBasis c, one_mul, hd, norm_prod]
  refine prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
  simpa only [c.orthonormal.1 i, one_mul] using norm_inner_le_norm (c i) (w i)

theorem gram_square_bound [FiniteDimensional ℂ E] (b : OrthonormalBasis (Fin n) ℂ E)
    (x y : Fin n → E) :
    ‖(Matrix.of fun i j => ⟪x i, y j⟫).det‖ ≤ (∏ i, ‖x i‖) * ∏ j, ‖y j‖ := by
  have heq : (Matrix.of fun i j => ⟪x i, y j⟫) =
      (b.toBasis.toMatrix x)ᴴ * b.toBasis.toMatrix y := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, ← b.sum_inner_mul_inner (x i) (y j)]
    refine sum_congr rfl fun k _ => ?_
    simp only [Matrix.conjTranspose_apply, Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      ← starRingEnd_apply, inner_conj_symm]
  rw [heq, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star]
  exact mul_le_mul (coordinate_det_bound b x) (coordinate_det_bound b y)
    (norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _)

theorem complex_gram_bound (x y : Fin n → E) :
    ‖(Matrix.of fun i j => ⟪x i, y j⟫).det‖ ≤ (∏ i, ‖x i‖) * ∏ j, ‖y j‖ := by
  classical
  by_cases h : (Matrix.of fun i j => ⟪x i, y j⟫).det = 0
  · rw [h, norm_zero]
    exact mul_nonneg (prod_nonneg fun _ _ => norm_nonneg _)
      (prod_nonneg fun _ _ => norm_nonneg _)
  let g : E →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi fun i => (innerSL ℂ (x i)).toLinearMap
  have hy : LinearIndependent ℂ y :=
    LinearIndependent.of_comp g (Matrix.linearIndependent_cols_of_det_ne_zero h)
  let K := Submodule.span ℂ (Set.range y)
  haveI : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_range y)
  have hd : finrank ℂ K = Fintype.card (Fin n) := finrank_span_eq_card hy
  let y' : Fin n → K := fun j => ⟨y j, Submodule.subset_span (Set.mem_range_self _)⟩
  let x' : Fin n → K := fun i => K.orthogonalProjection (x i)
  have heq : (Matrix.of fun i j => ⟪x i, y j⟫) =
      Matrix.of fun i j => ⟪x' i, y' j⟫ := by
    ext i j
    exact (Submodule.inner_orthogonalProjection_eq_of_mem_right K (y' j) (x i)).symm
  have hle (i : Fin n) : ‖x' i‖ ≤ ‖x i‖ :=
    (K.orthogonalProjection.le_opNorm (x i)).trans
      ((mul_le_mul_of_nonneg_right K.orthogonalProjection_norm_le (norm_nonneg _)).trans_eq
        (one_mul _))
  rw [heq]
  exact (gram_square_bound (gramSchmidtOrthonormalBasis hd y') x' y').trans
    (mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hle i))
      (prod_nonneg fun _ _ => norm_nonneg _))

end XuGap.Sprint05

#print axioms XuGap.Sprint05.coordinate_det_bound
#print axioms XuGap.Sprint05.gram_square_bound
#print axioms XuGap.Sprint05.complex_gram_bound
