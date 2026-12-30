import SiClaim
import SiSector

/-!
# Equal-mass parts of the nonzero locus and separation of pure fibers
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSymmetry SectorSpectrum SectorValue
namespace SectorSign
variable {T : Theory}

def Exchange {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (f : C(X,ℂ)) (σ : X ≃ₜ X) (A B : Set X) : Prop :=
  MeasurableSet A ∧ MeasurableSet B ∧ Disjoint A B ∧
  (σ ⁻¹' A) = B ∧ (σ ⁻¹' B) = A ∧ 0 < μ A ∧ μ A = μ B ∧
  ∀ x ∈ A, ∀ y ∈ B, f x ≠ 0 ∧ f y ≠ 0 ∧ f x ≠ f y

def PairClaim : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {f : C(X,ℂ)} {σ : X ≃ₜ X},
    MeasurePreserving σ μ μ → (∀ x, f (σ x) = -f x) → 0 < μ {x | f x ≠ 0} →
    (∃ A B, Exchange μ f σ A B ∧ A ∪ B = {x | f x ≠ 0}) ∧
    (∃ A B, Exchange μ f σ A B ∧ IsOpen A ∧ IsOpen B) ∧
    ∀ N : Set X, μ N = 0 → ∃ x, x ∉ N ∧ σ x ∉ N ∧ x ≠ σ x ∧
      f x ≠ 0 ∧ f (σ x) ≠ 0 ∧ f x ≠ f (σ x)

def RealizationClaim : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {f : C(X,ℂ)} {σ : X ≃ₜ X},
    MeasurePreserving σ μ μ → (∀ x, f (σ x) = -f x) → 0 < μ {x | f x ≠ 0} →
    ∀ P : X → Theory, (∀ᵐ x ∂μ, PureValue (P x) (f x)) →
      (∃ x, x ≠ σ x ∧ f x ≠ f (σ x) ∧
        DisjointFields (P x) (P (σ x)) ∧ DisjointFields (P (σ x)) (P x)) ∧
      ∃ A B, MeasurableSet A ∧ MeasurableSet B ∧ Disjoint A B ∧
        0 < μ A ∧ μ A = μ B ∧ ∀ x ∈ A, ∀ y ∈ B,
          f x ≠ f y ∧ DisjointFields (P x) (P y) ∧ DisjointFields (P y) (P x)

#print axioms SectorSign.Exchange
#print axioms SectorSign.PairClaim
#print axioms SectorSign.RealizationClaim
end SectorSign
