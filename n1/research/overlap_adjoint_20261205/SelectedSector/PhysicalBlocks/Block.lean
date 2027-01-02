import PhysicalBlocks.Read

/-! Bound the multilinear operator norm before evaluating any direction tuple. Local equality with the representative suffices at the center. -/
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

theorem block_norm (x y : X) (hk : k ≤ N) (h : ContDiff ℝ N (block U x y)) :
    ‖iteratedFDeriv ℝ k (block U x y) u‖ ≤
      ∑ i, ∑ j, ‖iteratedFDeriv ℝ k (fun w => U w (x,i) (y,j)) u‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  refine (matrix_norm _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← read x y i j v h hk]
  exact ContinuousMultilinearMap.le_opNorm _ v

theorem vector_bound (x : X) (hk : k ≤ N) (h : ContDiff ℝ N (vector a x)) :
    ‖iteratedFDeriv ℝ k (vector a x) u‖ ≤
      ∑ i, ‖iteratedFDeriv ℝ k (fun w => a w (x,i)) u‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  refine (vector_norm _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← read_vector x i v h hk]
  exact ContinuousMultilinearMap.le_opNorm _ v

theorem block_germ (eq : U =ᶠ[𝓝 u] V) (x y : X) (k : ℕ) :
    iteratedFDeriv ℝ k (block U x y) u = iteratedFDeriv ℝ k (block V x y) u := by
  have e : block U x y =ᶠ[𝓝 u] block V x y :=
    eq.fun_comp (fun A => A.submatrix (Prod.mk x) (Prod.mk y))
  exact (e.iteratedFDeriv ℝ k).eq_of_nhds

theorem vector_germ (eq : a =ᶠ[𝓝 u] b) (x : X) (k : ℕ) :
    iteratedFDeriv ℝ k (vector a x) u = iteratedFDeriv ℝ k (vector b x) u := by
  have e : vector a x =ᶠ[𝓝 u] vector b x :=
    eq.fun_comp (fun y => WithLp.toLp 2 (fun i => y (x,i)))
  exact (e.iteratedFDeriv ℝ k).eq_of_nhds

end
end XuGap.PhysicalBlocks
#print axioms XuGap.PhysicalBlocks.block_norm
#print axioms XuGap.PhysicalBlocks.vector_bound
#print axioms XuGap.PhysicalBlocks.block_germ
#print axioms XuGap.PhysicalBlocks.vector_germ
