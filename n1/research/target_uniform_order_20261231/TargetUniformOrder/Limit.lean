import TargetUniformOrder.Row
import TargetUniformOrder.Uniform

/-! The original lattice limit, with one finite derivative order and arbitrary constants at each large period. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

structure Preparation (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) : Prop where
  cutoff : IsCutoff c
  positive : ∀ m n, 0 < a m n
  spacing : ∀ m, Tendsto (a m) atTop (𝓝 0)
  coupling : ∀ m, Tendsto (β m) atTop atTop
  period : ∀ R : ℝ, ∀ᶠ m in atTop, ∀ᶠ n in atTop, R ≤ (N m n : ℝ) * a m n
  blocks : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0
  converges : Converges G j c N a β Z

def PeriodBounds (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (K : Set (Fin k → Space)), IsCompact K → K ⊆ ordered k →
    CommonOrder (latticeForm c N a β Z l) K

set_option maxHeartbeats 1200000 in
theorem assemble (P : Preparation G j c N a β Z) (H : PeriodBounds c N a β Z) :
    LatticeLimit G j c N a β Z := by
  refine ⟨P.cutoff,P.positive,P.spacing,P.coupling,P.period,P.blocks,P.converges,?_⟩
  intro k l K hK hO
  exact uniform hK (row P.converges l hK hO) (H k l K hK hO)

set_option maxHeartbeats 1200000 in
theorem lattice_iff :
    LatticeLimit G j c N a β Z ↔ Preparation G j c N a β Z ∧ PeriodBounds c N a β Z := by
  refine ⟨fun L => ⟨⟨L.cutoff,L.positive,L.spacing,L.coupling,L.period,L.blocks,L.converges⟩,?_⟩,
    fun h => assemble h.1 h.2⟩
  intro k l K hK hO
  exact UniformBound.common (A := latticeForm c N a β Z l) (L.bounded k l K hK hO)

end
end TargetReconstruction.UniformOrder
