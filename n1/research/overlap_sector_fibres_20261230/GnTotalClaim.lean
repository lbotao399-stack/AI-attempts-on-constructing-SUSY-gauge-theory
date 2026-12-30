import GnGlobalClaim
import GnGraphClaim

/-!
# The pointwise construction and the global unitary, with one common choice of fibers
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open SectorSpectrum SectorGNS
namespace SectorIntegral
variable {T : Theory} {X : Type} [TopologicalSpace X]


def TotalClaim : Prop :=
  ∀ {T : Theory} {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) {μ : Measure X},
    Seed T → Graded T → AlgebraOf T S → Readout T g μ → ∀ E, Projection T E →
    ∃ (F : localPoly T →ₗ[ℂ] C(X,ℂ)) (Q : X → Fiber T) (L : Bundle T X),
      Coordinates T E g F ∧ (∀ x, State T (atPoint F x) ∧
        Cyclic T (atPoint F x) (Q x) ∧ Closable (Q x)) ∧
      Sections T g μ Q ∧ Law T g μ Q L ∧
      (letI := L.normed
       letI := L.inner
       letI := L.complete
       Isometry g → Isometry L.mult)

#print axioms SectorIntegral.TotalClaim
end SectorIntegral
