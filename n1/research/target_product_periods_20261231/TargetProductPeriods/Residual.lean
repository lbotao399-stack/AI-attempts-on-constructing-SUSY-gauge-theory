import TargetProductPeriods.PeriodProducts

/-! Separate a directed product error from the existence of the fixed-period limits. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

def ProductClose (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (u : Factors k), Cuts u →
    Close (latticeForm c N a β Z l) (Boundary.tensor u) (target G j l (Boundary.tensor u))

theorem ProductLimits.close (H : ProductLimits G j c N a β Z) :
    ProductClose G j c N a β Z := by
  intro k l u hu
  obtain ⟨T,hi,ho⟩ := H k l u hu
  exact Close.of_limits hi ho

theorem ProductEstimates.thin (h : ProductEstimates c N a β Z)
    {φ : ℕ → ℕ → ℕ} (hφ : ∀ m, StrictMono (φ m)) :
    ProductEstimates c (thin φ N) (thin φ a) (thin φ β) (thin φ Z) := by
  intro k l D hD
  obtain ⟨s,hs⟩ := h k l D hD
  refine ⟨s,?_⟩
  filter_upwards [hs] with m hm
  obtain ⟨B,hB,hb⟩ := hm
  exact ⟨B,hB,(hφ m).tendsto_atTop.eventually hb⟩

end
end TargetReconstruction.UniformOrder
