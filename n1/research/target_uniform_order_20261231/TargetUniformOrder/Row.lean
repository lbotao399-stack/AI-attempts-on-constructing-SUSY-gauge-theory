import TargetUniformOrder.Lattice
import TargetUniformOrder.Point
import TargetReconstruction.Statements.Root

/-! Point bounds from convergence in the literal ordered test convention of the target. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def Converges (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) : Prop :=
  ∃ S : ℕ → ∀ k, (Fin k → Paper.Field) → TestSpace (Fin k → Space) → ℂ,
    (∀ k l f, TimeOrdered f → ∀ᶠ m in atTop,
      Tendsto (fun n => latticeCorrelation (N := N m n) (a m n) (β m n) c (Z m n) l f)
        atTop (𝓝 (S m k l f))) ∧
    ∀ k l f, TimeOrdered f → Tendsto (fun m => S m k l f) atTop
      (𝓝 (∫ y : Fin k → Space, f y * (∏ i, timeFactor (l i)) *
        G k y fun i => j (TargetReconstruction.unit (l i))))

variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

theorem row (h : Converges G j c N a β Z) {k : ℕ} (l : Fin k → Paper.Field)
    {K : Set (Fin k → Space)} (hK : IsCompact K) (hO : K ⊆ ordered k) :
    PointBounds (latticeForm c N a β Z l) K := by
  obtain ⟨S,hS,he⟩ := h
  apply point_bounds
  intro f hf
  have ht := timeOrdered_of_subset hK hO hf
  exact ⟨fun m => S m k l f,_,hS k l f ht,he k l f ht⟩

end
end TargetReconstruction.UniformOrder
