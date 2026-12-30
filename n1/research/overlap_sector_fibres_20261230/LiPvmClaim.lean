import LiSets

/-!
# Strong countable additivity of the diagonal projections on the full vacuum Hilbert space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum
namespace SectorLInfinity
variable {T : Theory}

def StrongAdditive (T : Theory) {X : Type} [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (μ : Measure X) (P : Set X → S) : Prop :=
  ∀ {ι : Type} [Countable ι] (A : ι → Set X), (∀ i, NullMeasurableSet (A i) μ) →
    (∀ i j, i ≠ j → μ (A i ∩ A j) = 0) → ∀ v : T.H,
    HasSum (fun i => (P (A i)).val v) ((P (⋃ i, A i)).val v)

def AdditiveClaim : Prop :=
  ∀ {T : Theory}, Seed T → ∀ {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
    (μ : Measure X), AlgebraOf T S → Readout T g μ →
    ∀ P, Events T g μ P → StrongAdditive T μ P

#print axioms SectorLInfinity.StrongAdditive
#print axioms SectorLInfinity.AdditiveClaim
end SectorLInfinity
