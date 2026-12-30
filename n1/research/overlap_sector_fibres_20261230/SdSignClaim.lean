import SdClaim

/-!
# Equivariant standard coordinates including a prescribed sign-changing function
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open CyclicSpectrum TopologicalSpace
namespace StandardSpectrum
variable {T : Theory}

def SignedResolution : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X), μ.Regular → IsProbabilityMeasure μ →
    SeparableSpace (Lp ℂ 2 μ) → ∀ (σ : X → X) (f : X → ℂ), Continuous σ →
    MeasurePreserving σ μ μ → (∀ x, σ (σ (σ (σ x))) = x) →
    Continuous f → (∀ x, f (σ x) = -f x) →
    ∃ (π : X → (ℂ × (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℂ))) (ν : Measure (ℂ × (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℂ))) (τ : (ℂ × (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℂ)) ≃ₜ (ℂ × (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℂ))),
      StandardBorelSpace (ℂ × (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℂ)) ∧ IsProbabilityMeasure ν ∧ Continuous π ∧
      IsCompact (Set.range π) ∧ ν (Set.range π) = 1 ∧ Resolution μ ν π ∧
      MeasurePreserving τ ν ν ∧ MeasurePreserving τ.symm ν ν ∧
      (∀ y, τ (τ (τ (τ y))) = y) ∧ (∀ y, (τ y).1 = -y.1) ∧
      (∀ x, (π x).1 = f x) ∧ ∀ x, τ (π x) = π (σ x)

#print axioms StandardSpectrum.SignedResolution
end StandardSpectrum
