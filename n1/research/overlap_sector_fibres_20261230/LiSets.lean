import LiClaim

/-!
# Measurable events, clopen representatives and their projection calculus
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

def Events (T : Theory) {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
    (μ : Measure X) (P : Set X → S) : Prop :=
  ∀ A, NullMeasurableSet A μ →
    (g (P A) : X → ℂ) =ᵐ[μ] A.indicator (fun _ => (1 : ℂ))

def IndicatorClaim : Prop :=
  ∀ {T : Theory}, Seed T →
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [MeasurableSpace X] [BorelSpace X]
      {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
      (μ : Measure X), AlgebraOf T S → Readout T g μ → Onto T g μ →
      (∃ P, Events T g μ P) ∧
      ∀ A, NullMeasurableSet A μ → ∃! D : Set X, IsClopen D ∧ D =ᵐ[μ] A

def EventLaws (T : Theory) {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (μ : Measure X) (P : Set X → S) : Prop :=
  P ∅ = 0 ∧ P univ = 1 ∧
  (∀ A, NullMeasurableSet A μ → star (P A) = P A ∧ P A * P A = P A ∧
    ⟪(T.Ω : T.H),(P A).val T.Ω⟫_ℂ = (μ.real A : ℂ) ∧
    (P A = 0 ↔ μ A = 0) ∧ P Aᶜ = 1 - P A ∧
    ∀ B, NullMeasurableSet B μ → P (A ∩ B) = P A * P B ∧
      (P A = P B ↔ A =ᵐ[μ] B) ∧ (P A * P B = P A ↔ μ (A \ B) = 0)) ∧
  (∀ D : S, D * D = D → ∃! A : Set X, IsClopen A ∧ P A = D) ∧
  ∀ A : ℕ → Set X, (∀ n, NullMeasurableSet (A n) μ) →
    ∀ B : S, P (⋃ n, A n) * B = P (⋃ n, A n) ↔ ∀ n, P (A n) * B = P (A n)

def BooleanClaim : Prop :=
  ∀ {T : Theory}, Seed T →
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [MeasurableSpace X] [BorelSpace X]
      {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
      (μ : Measure X), AlgebraOf T S → Readout T g μ → ∀ P,
      Events T g μ P → EventLaws T μ P

#print axioms SectorLInfinity.Events
#print axioms SectorLInfinity.IndicatorClaim
#print axioms SectorLInfinity.EventLaws
#print axioms SectorLInfinity.BooleanClaim
end SectorLInfinity
