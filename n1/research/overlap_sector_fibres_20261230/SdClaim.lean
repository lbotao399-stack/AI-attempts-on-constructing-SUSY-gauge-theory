import CyClaim

/-!
# A standard Borel realization of a compact spectral probability space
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

def AllSets {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (π : X → Y) : Prop :=
  ∀ A : Set X, MeasurableSet A → ∃ B : Set Y, MeasurableSet B ∧ A =ᵐ[μ] π ⁻¹' B

def Resolution {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (ν : Measure Y) (π : X → Y) : Prop :=
  MeasurePreserving π μ ν ∧ AllSets μ π ∧
  ∃! W : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ, ∀ f, W f =ᵐ[μ] f ∘ π

def ResolutionClaim : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X), μ.Regular → IsProbabilityMeasure μ →
    SeparableSpace (Lp ℂ 2 μ) →
    ∃ (π : X → ℕ → ℂ) (ν : Measure (ℕ → ℂ)), Continuous π ∧ StandardBorelSpace (ℕ → ℂ) ∧
      IsProbabilityMeasure ν ∧ IsCompact (Set.range π) ∧ ν (Set.range π) = 1 ∧
      Resolution μ ν π

#print axioms StandardSpectrum.AllSets
#print axioms StandardSpectrum.Resolution
#print axioms StandardSpectrum.ResolutionClaim
end StandardSpectrum
