import TargetProductPeriods.WeightOrder
import TargetProductPeriods.WeightError
import TargetProductPeriods.MarkedRoot

/-! Reconstruct along a shared subsequence when a compensated vacuum limit and marked estimates are supplied. -/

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

variable {P : Path c N a β Z} {w : ℕ → ℕ → ℂ} {Δ : ℕ → ℂ}

theorem weighted_marked_iff (h : VacuumLimit P w Δ) :
    (WeightedOrders P w ∧ WeightedErrors G j P w Δ) ↔ MarkedOrders P ∧ MarkedErrors G j P :=
  ⟨fun h' => ⟨h'.1.marked h,h'.2.marked h⟩,fun h' => ⟨h'.1.weighted h,h'.2.weighted h⟩⟩

theorem compensated_limit (P : Path c N a β Z) (hs : CenteredRows N c)
    (E : Euclidean o G) (H : TargetLabels o o' j) (h₀ : CenteredPoints G j)
    (h : VacuumLimit P w Δ) (B : WeightedOrders P w) (p : WeightedErrors G j P w Δ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      LatticeLimit G j c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) :=
  marked_limit P hs E H h₀ (B.marked h) (p.marked h)

theorem compensated_root {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w' : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (P : Path c N a β Z) (hs : CenteredRows N c)
    (h₀ : CenteredPoints G j) (h : VacuumLimit P w Δ)
    (B : WeightedOrders P w) (p : WeightedErrors G j P w Δ)
    (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w')
    (flux : UpperFluxLaws o G j δ z y) (s : ShortDistance o G j) :
    SuperYangMills :=
  marked_root span P hs h₀ (B.marked h) (p.marked h) E H laws flux s

end
end TargetReconstruction.UniformOrder
