import CyClaim

/-!
# Every essentially bounded function has a unique continuous coordinate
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

def Onto (T : Theory) {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (μ : Measure X) : Prop :=
  ∀ f : X → ℂ, MemLp f ∞ μ → ∃! B : S, (g B : X → ℂ) =ᵐ[μ] f

def DiagonalClaim : Prop :=
  ∀ {T : Theory}, Seed T → Graded T →
    ∀ {X : Type} [TopologicalSpace X] [MeasurableSpace X]
      {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
      (μ : Measure X), AlgebraOf T S → Readout T g μ →
      ∀ U, Realization T g μ U → Onto T g μ

def CompleteClaim : Prop :=
  ∀ {T : Theory}, Seed T → Graded T →
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [MeasurableSpace X] [BorelSpace X]
      {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
      (μ : Measure X), AlgebraOf T S → Readout T g μ → Onto T g μ →
      ∀ f : X → ℂ, MemLp f ∞ μ ↔ ∃! F : C(X,ℂ), (F : X → ℂ) =ᵐ[μ] f

def IsometryClaim : Prop :=
  ∀ {T : Theory}, Seed T →
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [MeasurableSpace X] [BorelSpace X]
      {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
      (μ : Measure X), AlgebraOf T S → Isometry g → Readout T g μ → Onto T g μ →
      ∃! J : Lp ℂ ∞ μ ≃ₗᵢ[ℂ] S, ∀ f : Lp ℂ ∞ μ, (g (J f) : X → ℂ) =ᵐ[μ] f

def PositiveClaim : Prop :=
  ∀ {T : Theory}, Seed T →
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [MeasurableSpace X] [BorelSpace X]
      {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
      (μ : Measure X), AlgebraOf T S → Readout T g μ → Onto T g μ →
      ∀ (f : X → ℝ) (a b : ℝ), AEMeasurable f μ → (∀ᵐ x ∂μ, a ≤ f x ∧ f x ≤ b) →
        ∃! F : C(X,ℝ), (F : X → ℝ) =ᵐ[μ] f ∧ (∀ x, a ≤ F x ∧ F x ≤ b) ∧
          ∃ B : S, (∀ x, g B x = (F x : ℂ)) ∧ B.val.adjoint = B.val

#print axioms SectorLInfinity.Onto
#print axioms SectorLInfinity.DiagonalClaim
#print axioms SectorLInfinity.CompleteClaim
#print axioms SectorLInfinity.IsometryClaim
#print axioms SectorLInfinity.PositiveClaim
end SectorLInfinity
