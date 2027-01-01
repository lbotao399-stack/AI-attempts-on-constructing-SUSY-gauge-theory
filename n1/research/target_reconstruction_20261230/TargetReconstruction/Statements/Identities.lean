import TargetReconstruction.Statements.Sectors

/-!
# Identities between smeared fields pass to the sectors (Step 21): statement

Step 28 builds the charges in each sector. It uses identities such as `C φ(h) - φ(h) C - λ(h) = 0`, where `C` is a smeared current: finite
combinations of products of smeared fields that vanish in the average. This statement passes them to almost every sector, with one null set for all
test functions. This file has definitions only.
-/

namespace TargetReconstruction
open MeasureTheory Paper
open scoped Topology
noncomputable section

/-- **Identities in the sectors.** A finite combination of products of smeared fields, whose test functions depend continuously on a parameter `x`, vanishes on
the domain of `T` for each `x`. Then for almost every sector it vanishes on the domain of the sector, for all `x` at once.

The parameter space is separable: a point (one identity), `ℕ` (countably many), a space of test functions, or a class of admissible tuples of test
functions. For a countable family of combinations (labels, lengths) take the union of the null sets. The sectors need no uniqueness of the vacuum here. -/
def SectorIdentities : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V) (hT : Wightman o T),
    (∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤) →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory V), Decomposes o T hT P F →
    ∀ (X : Type) [TopologicalSpace X] [TopologicalSpace.SeparableSpace X] (n : ℕ) (c : Fin n → ℂ) (m : Fin n → ℕ)
      (v : ∀ i, Fin (m i) → V) (f : ∀ i, Fin (m i) → X → Test), (∀ i j, Continuous (f i j)) →
      (∀ x (ψ : T.domain), ∑ i, c i • T.word (List.ofFn fun j => (v i j, f i j x)) ψ = 0) →
      ∀ᵐ s ∂P, ∀ x (ψ : (F s).domain), ∑ i, c i • (F s).word (List.ofFn fun j => (v i j, f i j x)) ψ = 0

end
end TargetReconstruction
