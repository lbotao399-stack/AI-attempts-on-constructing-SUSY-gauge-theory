import TargetProductPeriods.DoubleData

/-! Extract the exact input array, including its parity and period conditions. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

theorem path_of_lattice (L : LatticeLimit G j c N a β Z) :
    Path c N a β Z :=
  ⟨L.cutoff,L.positive,L.spacing,L.coupling,L.period,L.blocks⟩

end
end TargetReconstruction.UniformOrder
