import TargetProductPeriods.OneDepth

/-! A condition on arbitrarily accurate product readings suffices after one common selection. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

theorem close_product_iff {o : Ops V} (E : Euclidean o G) :
    (∃ (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
      (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ), LatticeLimit G j c N a β Z) ↔
    (∃ (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
      (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ),
        Path c N a β Z ∧ ProductEstimates c N a β Z ∧ ProductClose G j c N a β Z) := by
  constructor
  · rintro ⟨N,a,β,Z,L⟩
    exact ⟨N,a,β,Z,path_of_lattice L,estimates_of_lattice L,(limits_of_lattice L).close⟩
  rintro ⟨N,a,β,Z,P,H,h⟩
  obtain ⟨φ,_,L⟩ := shared_limit E P H h
  exact ⟨_,_,_,_,L⟩

end
end TargetReconstruction.UniformOrder
