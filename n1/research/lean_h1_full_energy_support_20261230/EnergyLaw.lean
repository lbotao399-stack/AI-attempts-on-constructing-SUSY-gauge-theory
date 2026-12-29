import EnergyUnique
import EnergyMarginal

/-!
# Unique energy laws for all Hilbert vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open XuGap
namespace GoT.Energy

open GoT.Ward
variable {T : Theory}

theorem exists_unique (b : Base T) (x : T.H) : ∃! μ : Measure ℝ, Law T x μ :=
  ⟨marginal b x, represents b x, fun _ r => unique r (represents b x)⟩

theorem law_test (b : Base T) (s : Set ℝ) :
    (∀ x, ∀ μ, Law T x μ → μ s = 0) ↔ ∀ x, marginal b x s = 0 := by
  refine ⟨fun h x => h x _ (represents b x), ?_⟩
  intro r x μ p
  rw [unique p (represents b x)]
  exact r x

#print axioms GoT.Energy.exists_unique
#print axioms GoT.Energy.law_test
end GoT.Energy
