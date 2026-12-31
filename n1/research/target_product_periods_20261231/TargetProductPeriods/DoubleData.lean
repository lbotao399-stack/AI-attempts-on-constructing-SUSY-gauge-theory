import TargetProductPeriods.TwoScales

/-! The original array of regulators and the separate inputs required on each ordered rectangle. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

def ProductEstimates (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (D : Box k), Separated D →
    ProductOrder (latticeForm c N a β Z l) D

def ProductLimits (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (u : Factors k), Cuts u →
    ReadsTo (latticeForm c N a β Z l) u (target G j l (Boundary.tensor u))

theorem limits_of_lattice (h : LatticeLimit G j c N a β Z) :
    ProductLimits G j c N a β Z := by
  obtain ⟨T,hi,ho⟩ := h.converges
  exact fun k l u hu =>
    ⟨fun m => T m k l (Boundary.tensor u),hi _ _ _ hu.time,ho _ _ _ hu.time⟩

end
end TargetReconstruction.UniformOrder
