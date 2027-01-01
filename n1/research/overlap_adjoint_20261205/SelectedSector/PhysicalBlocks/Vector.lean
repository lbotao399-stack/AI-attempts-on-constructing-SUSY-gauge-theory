import PhysicalBlocks.Matrix

/-! The source and the mean use the Euclidean vector norm, from order zero through N. Keep the factor t throughout. -/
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

def VectorBounds (N : ℕ) (u : E) (t D : ℝ) (τ : X → ℝ)
    (T : ℝ) (a : E → X × Fin 3 → ℝ) : Prop :=
  ∀ x k, k ≤ N → ((τ x)^k)⁻¹ * ‖iteratedFDeriv ℝ k (vector a x) u‖ ≤
    3*(D^k*(t*T))

theorem vector_control (h : ∀ i, priced N u (D*τ i.1) (t*T) (fun w => a w i))
    (hw : ∀ x, 0 < τ x) : VectorBounds N u t D τ T a := by
  intro x k hi
  have b := collect_vector (D := D*τ x) x (fun i => h (x,i)) hi
  rw [inv_mul_le_iff₀ (pow_pos (hw x) k)]
  exact b.trans_eq (by rw [mul_pow]; ring)

theorem VectorBounds.transfer (h : VectorBounds N u t D τ T a) (eq : a =ᶠ[𝓝 u] b) :
    VectorBounds N u t D τ T b := by
  intro x k hk
  rw [← vector_germ eq x k]
  exact h x k hk

variable [Fintype X]

theorem matrix_control (h : Both N u t D (fun z => τ z.1) (fun i j => d i.1 j.1) ρ P U)
    (g : Geometry (fun i j : X × Fin 3 => d i.1 j.1))
    (ht : 0 ≤ t) (hd : 0 ≤ D) (hw : ∀ x, 0 < τ x) (eq : U =ᶠ[𝓝 u] V) :
    MatrixBounds N u t D τ d ρ P V :=
  (block_control h g ht hd hw).transfer eq

end
end XuGap.PhysicalBlocks
#print axioms XuGap.PhysicalBlocks.VectorBounds
#print axioms XuGap.PhysicalBlocks.vector_control
#print axioms XuGap.PhysicalBlocks.VectorBounds.transfer
#print axioms XuGap.PhysicalBlocks.matrix_control
