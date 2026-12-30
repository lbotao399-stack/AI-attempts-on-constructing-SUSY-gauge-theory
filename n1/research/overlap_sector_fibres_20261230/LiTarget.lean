import LiDensityClaim
import LiOpsClaim
import LiPvmClaim
import LiTopology

/-!
# The full diagonal algebra on an arbitrary compact probability model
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

def CompleteDiagonal (T : Theory) {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (μ : Measure X) : Prop :=
  Onto T g μ ∧
  (∀ f : X → ℂ, MemLp f ∞ μ ↔ ∃! F : C(X,ℂ), (F : X → ℂ) =ᵐ[μ] f) ∧
  (∀ (f : X → ℝ) (a b : ℝ), AEMeasurable f μ → (∀ᵐ x ∂μ, a ≤ f x ∧ f x ≤ b) →
    ∃! F : C(X,ℝ), (F : X → ℝ) =ᵐ[μ] f ∧ (∀ x, a ≤ F x ∧ F x ≤ b) ∧
      ∃ B : S, (∀ x, g B x = (F x : ℂ)) ∧ B.val.adjoint = B.val) ∧
  (∃! J, Functional T g μ J) ∧ RegularEvents μ ∧
  (∃ P, Events T g μ P ∧ EventLaws T μ P ∧ StrongAdditive T μ P) ∧
  (SectorSpectrum.Density T g μ ↔ MeasurableDensities T g μ)

def Supplied : Prop :=
  ∀ {T : Theory}, Seed T → Graded T →
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [MeasurableSpace X] [BorelSpace X]
      {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
      (μ : Measure X), AlgebraOf T S → Isometry g → Readout T g μ →
      ∀ U, Realization T g μ U → CompleteDiagonal T g μ

def Target : Prop :=
  CyclicClaim → ∀ {T : Theory}, Seed T → Graded T →
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [MeasurableSpace X] [BorelSpace X]
      {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
      (μ : Measure X), AlgebraOf T S → Isometry g → Readout T g μ →
      CompleteDiagonal T g μ

def Model (T : Theory) (X : Type) (t : TopologicalSpace X) (m : MeasurableSpace X) : Prop :=
  letI := t
  letI := m
  ∃ h : CompactSpace X, letI := h
  T2Space X ∧ BorelSpace X ∧
  ∃ (S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)) (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (μ : Measure X),
    AlgebraOf T S ∧ Isometry g ∧ Readout T g μ ∧
    (∀ ν : Measure X, Readout T g ν → ν = μ) ∧
    (∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U) ∧
    SectorSpectrum.Density T g μ ∧ Symmetry T g μ ∧
    (∃! U, Realization T g μ U) ∧ CompleteDiagonal T g μ ∧ MeasurableDensities T g μ

def ModelClaim : Prop :=
  CyclicClaim → ∀ {T : Theory}, Seed T → Graded T →
    ∀ {X : Type} {t : TopologicalSpace X} {m : MeasurableSpace X},
    SectorSpectrum.Model T X t m → Model T X t m

#print axioms SectorLInfinity.CompleteDiagonal
#print axioms SectorLInfinity.Supplied
#print axioms SectorLInfinity.Target
#print axioms SectorLInfinity.Model
#print axioms SectorLInfinity.ModelClaim
end SectorLInfinity
