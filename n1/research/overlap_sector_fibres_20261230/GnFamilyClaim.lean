import GnClaim

/-!
# Continuous matrix coefficients and their integrals over the spectrum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open SectorSpectrum
namespace SectorGNS

def Sections (T : Theory) {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
    (μ : Measure X) (Q : X → Fiber T) : Prop :=
  (∀ A B, Continuous (fun x => pair (Q x) A B)) ∧
  (∀ A, Continuous (fun x => size (Q x) A)) ∧
  (∀ A B, ∫ x, pair (Q x) A B ∂μ =
    ⟪(A.val T.Ω : T.H),(B.val T.Ω : T.H)⟫_ℂ) ∧
  (∀ A, ∫ x, size (Q x) A ^ 2 ∂μ = ‖(A.val T.Ω : T.H)‖ ^ 2) ∧
  ∀ (A B : localPoly T) (Y Z : S),
    ∫ x, conj (g Y x) * g Z x * pair (Q x) A B ∂μ =
      ⟪Y.val (A.val T.Ω : T.H),Z.val (B.val T.Ω : T.H)⟫_ℂ

def FamilyClaim : Prop :=
  ∀ {T : Theory} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) {μ : Measure X},
    Seed T → Graded T → AlgebraOf T S → Readout T g μ → ∀ E, Projection T E →
    ∃ (F : localPoly T →ₗ[ℂ] C(X,ℂ)) (Q : X → Fiber T), Coordinates T E g F ∧
      (∀ x, State T (atPoint F x) ∧ Cyclic T (atPoint F x) (Q x)) ∧ Sections T g μ Q

#print axioms SectorGNS.Sections
#print axioms SectorGNS.FamilyClaim
end SectorGNS
