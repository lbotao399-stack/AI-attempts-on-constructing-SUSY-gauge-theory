import SdOntoClaim
import LiTarget
import SpcClaim

/-!
# The central probability space with a standard Borel base and full diagonal algebra
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open StandardSpectrum SectorLInfinity CyclicSpectrum TopologicalSpace
namespace BorelCoordinates
variable {T : Theory}

open scoped ENNReal

def CompactToBorel : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → EnergyBound T →
    (∀ n, FiniteDimensional ℂ (T.dim n)) → (∀ V, ∃ n, V ∈ T.dim n) →
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [MeasurableSpace X] [BorelSpace X]
      {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
      (μ : Measure X), AlgebraOf T S → Isometry g → Readout T g μ →
      CompleteDiagonal T g μ ∧
      ∃ (π : X → ℕ → ℂ) (ν : Measure (ℕ → ℂ)), Continuous π ∧
        StandardBorelSpace (ℕ → ℂ) ∧ IsProbabilityMeasure ν ∧
        IsCompact (Set.range π) ∧ ν (Set.range π) = 1 ∧ Resolution μ ν π ∧
        ∃ (z : S →ₗ[ℂ] Lp ℂ 2 ν) (V : Lp ℂ 2 ν →ₗᵢ[ℂ] T.H),
          Scalars T g μ ν π z ∧ Acts T ν z V ∧
          ∃! K : Lp ℂ ∞ ν ≃ₗᵢ[ℂ] S,
            (∀ f, z (K f) =ᵐ[ν] f) ∧ (∀ f, (g (K f) : X → ℂ) =ᵐ[μ] f ∘ π)

#print axioms BorelCoordinates.CompactToBorel
end BorelCoordinates
