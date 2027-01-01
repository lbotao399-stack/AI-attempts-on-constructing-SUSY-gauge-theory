import TargetProductPeriods.EvenErrors
import TargetProductPeriods.CloseCenter
import TargetProductPeriods.EvenOrders
import TargetProductPeriods.CenterGrid

/-! One same-depth refinement of the physical arrays needs only two raw estimates and the two centered values. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {o : Ops V} {o' : Ops (Paper.Field → ℂ)}

variable {D : Box k} {u : Factors k} {P : Path c N a β Z}

theorem marked_error_iff (P : Path c N a β Z) (hs : CenteredRows N c)
    (E : Euclidean o G) (H : TargetLabels o o' j) :
    ProductClose G j c N a β Z ↔ CenteredPoints G j ∧ MarkedErrors G j P :=
  ⟨fun h => ⟨h.center P hs E,h.errors P⟩,fun h => h.2.close hs E H h.1⟩

theorem marked_limit (P : Path c N a β Z) (hs : CenteredRows N c)
    (E : Euclidean o G) (H : TargetLabels o o' j) (h₀ : CenteredPoints G j)
    (B : MarkedOrders P) (h : MarkedErrors G j P) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      LatticeLimit G j c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) :=
  shared_limit E P ((marked_orders_iff P hs).mp B) (h.close hs E H h₀)

theorem marked_necessary (L : LatticeLimit G j c N a β Z) (P : Path c N a β Z)
    (hs : CenteredRows N c) (E : Euclidean o G) :
    CenteredPoints G j ∧ MarkedOrders P ∧ MarkedErrors G j P :=
  ⟨(limits_of_lattice L).close.center P hs E,
    (marked_orders_iff P hs).mpr (estimates_of_lattice L),(limits_of_lattice L).close.errors P⟩

end
end TargetReconstruction.UniformOrder
