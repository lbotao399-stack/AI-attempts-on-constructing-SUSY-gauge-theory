import LiSets

/-!
# Closure of open events, singleton atoms and measurable splitting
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

def RegularEvents {X : Type} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) : Prop :=
  (∀ A, NullMeasurableSet A μ → ∃! D : Set X, IsClopen D ∧ D =ᵐ[μ] A) ∧
  (∀ U : Set X, IsOpen U → IsClopen (closure U) ∧ closure U =ᵐ[μ] U) ∧
  (∀ x : X, 0 < μ {x} ↔ IsOpen ({x} : Set X)) ∧
  ∀ A, NullMeasurableSet A μ → 0 < μ A →
    (∃ x : X, A =ᵐ[μ] ({x} : Set X)) ∨
    ∃ B, IsClopen B ∧ 0 < μ (A ∩ B) ∧ 0 < μ (A \ B)

def TopologyClaim : Prop :=
  ∀ {T : Theory}, Seed T →
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [MeasurableSpace X] [BorelSpace X]
      {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
      (μ : Measure X), AlgebraOf T S → Readout T g μ → Onto T g μ → RegularEvents μ

def NoAtomsClaim : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [NoAtoms μ], RegularEvents μ → ∀ A, NullMeasurableSet A μ → 0 < μ A →
    ∃ B C, NullMeasurableSet B μ ∧ NullMeasurableSet C μ ∧ Disjoint B C ∧
      B ∪ C = A ∧ 0 < μ B ∧ 0 < μ C

#print axioms SectorLInfinity.RegularEvents
#print axioms SectorLInfinity.TopologyClaim
#print axioms SectorLInfinity.NoAtomsClaim
end SectorLInfinity
