import LiClaim

/-!
# Dominated functionals have unique measurable densities modulo null sets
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

def Describes (T : Theory) {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (μ : Measure X)
    (E : T.H → T.U.smooth) (F : localPoly T →ₗ[ℂ] ℂ) (c : ℝ) (f : X → ℝ) : Prop :=
  AEMeasurable f μ ∧ (∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ c) ∧
  ∀ (A : localPoly T) (Z : S), SectorLimit.LiftFor T E A.val Z.val →
    F A = ∫ x, (f x : ℂ) * g Z x ∂μ

def MeasurableDensities (T : Theory) {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (μ : Measure X) : Prop :=
  ∀ E, Projection T E → ∀ (F : localPoly T →ₗ[ℂ] ℂ) (c : ℝ), 0 ≤ c →
    (DominatedState.Domination T F c ↔ ∃ f, Describes T g μ E F c f ∧
      ∀ u, Describes T g μ E F c u → u =ᵐ[μ] f)

def DensityClaim : Prop :=
  ∀ {T : Theory}, Seed T →
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [MeasurableSpace X] [BorelSpace X]
      {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
      (μ : Measure X), AlgebraOf T S → Readout T g μ → Onto T g μ →
      (SectorSpectrum.Density T g μ ↔ MeasurableDensities T g μ)

#print axioms SectorLInfinity.Describes
#print axioms SectorLInfinity.MeasurableDensities
#print axioms SectorLInfinity.DensityClaim
end SectorLInfinity
