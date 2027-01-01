import PhysicalBlocks.Uniform

/-! Use the Hilbert operator norm of the three real color components, including off-diagonal matrix units. -/
namespace XuGap.PhysicalBlocks
noncomputable section
open scoped BigOperators

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator ContDiff
open ColumnWeights (Precision Endpoints)
open WeightedWindows (Both)
open WindowJets (Bounds Geometry)
open WickJets (priced)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} {u : E} {k N : ℕ} {t D ρ P T : ℝ}
    {τ : X → ℝ} {d : X → X → ℝ}
    {U V : E → Matrix (X × Fin 3) (X × Fin 3) ℝ}
    {a b : E → X × Fin 3 → ℝ}

theorem unit_norm (i j : Fin 3) (x : ℝ) :
    ‖(Matrix.single i j x : Matrix (Fin 3) (Fin 3) ℝ)‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq,sq,← Matrix.l2_opNorm_conjTranspose_mul_self,Matrix.conjTranspose_single,
    star_trivial,Matrix.single_mul_single_same,← Matrix.diagonal_single,
    Matrix.l2_opNorm_diagonal,Pi.norm_single,norm_mul]

theorem matrix_norm (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => unit_norm i j _)

theorem vector_norm (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ≤ ∑ i, ‖x i‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,sq (∑ i, ‖x i‖),Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => ‖x j‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ _)) (norm_nonneg _)

end
end XuGap.PhysicalBlocks
#print axioms XuGap.PhysicalBlocks.unit_norm
#print axioms XuGap.PhysicalBlocks.matrix_norm
#print axioms XuGap.PhysicalBlocks.vector_norm
