import GsClaim
import ChVTarget

/-!
# Cyclic coordinates on the entire invariant subspace
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
namespace CyclicSpectrum
variable {T : Theory}

def Realization (T : Theory) {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (μ : Measure X) (U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H) : Prop :=
  (∀ v : T.H, Fixed T v ↔ ∃ f, U f = v) ∧
  (∀ f : Lp ℂ 2 μ, f =ᵐ[μ] (fun _ => 1) → U f = (T.Ω : T.H)) ∧
  ∀ B : S, ∀ f h : Lp ℂ 2 μ, h =ᵐ[μ] (fun x => g B x * f x) ↔ U h = B.val (U f)

def CyclicClaim : Prop :=
  ∀ {T : Theory}, Seed T → Graded T →
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [MeasurableSpace X] [BorelSpace X]
      {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
      (μ : Measure X), AlgebraOf T S → Readout T g μ →
      ∃! U, Realization T g μ U

def Implements (T : Theory) {X : Type} [TopologicalSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
    (z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)) (φ : T.L → X → ℂ) : Prop :=
  ∀ V, ∃ B : S, Lifts T (z V) B.val ∧ ‖B.val‖ = ‖z V‖ ∧ ∀ x, φ V x = g B x

def CoordinateClaim : Prop :=
  ∀ {T : Theory}, Seed T → Graded T →
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [MeasurableSpace X] [BorelSpace X]
      {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
      (μ : Measure X), AlgebraOf T S → Readout T g μ →
    ∀ E, Projection T E → ∀ z, Values T E z →
      ∃ φ J w, Implements T g z φ ∧ Coordinates T μ z φ J w

#print axioms CyclicSpectrum.Realization
#print axioms CyclicSpectrum.CyclicClaim
#print axioms CyclicSpectrum.Implements
#print axioms CyclicSpectrum.CoordinateClaim
end CyclicSpectrum
