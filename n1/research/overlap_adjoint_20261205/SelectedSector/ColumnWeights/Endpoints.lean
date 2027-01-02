import WindowJets.Floor

/-! A common nonnegative matrix dominates derivatives based at either endpoint. A principal restriction compresses only matrix indices, so the original row labels survive. -/
namespace XuGap.ColumnWeights
noncomputable section
open scoped BigOperators

open WindowJets (marked Bounds)
open WickJets (priced)
open Matrix Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N k : ℕ} {x : E} {t D ρ B : ℝ}
    {G I : Type} {d : G → G → ℝ} {τ : G → ℝ}
    {U : E → Matrix G G ℝ} {L : Matrix G G ℝ}

def Endpoints (N : ℕ) (x : E) (t D : ℝ) (τ : G → ℝ) (U : E → Matrix G G ℝ)
    (L : Matrix G G ℝ) : Prop :=
  ∀ i j, marked N x t (D*τ i) (L i j) (fun w => U w i j) ∧
    marked N x t (D*τ i) (L j i) (fun w => U w j i)

theorem Endpoints.restrict (b : Endpoints N x t D τ U L) (e : I ↪ G) :
    Endpoints N x t D (τ ∘ e) (fun w => (U w).submatrix e e) (L.submatrix e e) :=
  fun i j => b (e i) (e j)

theorem Endpoints.flip (b : Endpoints N x t D τ U L) :
    Endpoints N x t D τ (fun w => (U w)ᵀ) Lᵀ :=
  fun i j => (b i j).symm

theorem restrict_bounds [Fintype G] [Fintype I] (b : Bounds d ρ L B) (e : I ↪ G) :
    Bounds (fun i j => d (e i) (e j)) ρ (L.submatrix e e) B := by
  refine ⟨fun i j => b.nn (e i) (e j),b.cost,?_,?_⟩
  · intro i
    exact (WindowJets.restrict_sum e (fun j => L (e i) j * Real.exp (ρ*d (e i) j))
      (fun _ => mul_nonneg (b.nn _ _) (Real.exp_nonneg _))).trans (b.row _)
  intro j
  exact (WindowJets.restrict_sum e (fun i => L i (e j) * Real.exp (ρ*d i (e j)))
    (fun _ => mul_nonneg (b.nn _ _) (Real.exp_nonneg _))).trans (b.col _)

theorem restrict_geometry (g : WindowJets.Geometry d) (e : I ↪ G) :
    WindowJets.Geometry (fun i j => d (e i) (e j)) :=
  ⟨fun _ => g.diag _,fun _ _ => g.nn _ _,fun _ _ => g.symm _ _,fun _ _ _ => g.tri _ _ _⟩

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.Endpoints
#print axioms XuGap.ColumnWeights.Endpoints.restrict
#print axioms XuGap.ColumnWeights.Endpoints.flip
#print axioms XuGap.ColumnWeights.restrict_bounds
#print axioms XuGap.ColumnWeights.restrict_geometry
