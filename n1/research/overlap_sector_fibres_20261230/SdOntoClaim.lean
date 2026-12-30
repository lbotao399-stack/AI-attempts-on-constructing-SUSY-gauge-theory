import SdLaws

/-!
# Surjectivity and uniqueness of the bounded diagonal algebra after transport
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

open scoped ENNReal

def BoundedClaim : Prop :=
  ∀ {T : Theory} {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace Y] {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (μ : Measure X) (ν : Measure Y) (π : X → Y),
    Resolution μ ν π → ∀ z, Scalars T g μ ν π z →
    ∀ J : Lp ℂ ∞ μ ≃ₗᵢ[ℂ] S, (∀ f, (g (J f) : X → ℂ) =ᵐ[μ] f) →
    ∃! K : Lp ℂ ∞ ν ≃ₗᵢ[ℂ] S,
      (∀ f, z (K f) =ᵐ[ν] f) ∧
      (∀ f, (g (K f) : X → ℂ) =ᵐ[μ] f ∘ π)

#print axioms StandardSpectrum.BoundedClaim
end StandardSpectrum
