import DmClaim
import SzClaim

/-!
# An integral representation on the spectrum of the weak commutant
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorSpectrum
variable {T : Theory}

def AlgebraOf (T : Theory) (S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)) : Prop :=
  ∀ B, B ∈ S ↔ Single T B

def Readout (T : Theory) {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
    (μ : Measure X) : Prop :=
  μ.Regular ∧ IsProbabilityMeasure μ ∧
  ∀ B : S, ∫ x, g B x ∂μ = ⟪(T.Ω : T.H),B.val (T.Ω : T.H)⟫_ℂ

def Density (T : Theory) {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
    (μ : Measure X) : Prop :=
  ∀ E, Projection T E → ∀ (F : localPoly T →ₗ[ℂ] ℂ) (c : ℝ), 0 ≤ c →
    (Domination T F c ↔ ∃! f : C(X,ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ c) ∧
      ∀ (A : localPoly T) (Z : S), SectorLimit.LiftFor T E A.val Z.val →
        F A = ∫ x, (f x : ℂ) * g Z x ∂μ)

def Symmetry (T : Theory) {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
    (μ : Measure X) : Prop :=
  ∀ α : S ≃⋆ₐ[ℂ] S,
    (∀ B : S, ⟪(T.Ω : T.H),(α B).val (T.Ω : T.H)⟫_ℂ =
      ⟪(T.Ω : T.H),B.val (T.Ω : T.H)⟫_ℂ) →
    ∃! σ : X ≃ₜ X, MeasurePreserving σ μ μ ∧ ∀ B x, g (α B) x = g B (σ x)

def Model (T : Theory) (X : Type) (t : TopologicalSpace X) (m : MeasurableSpace X) : Prop :=
  letI := t
  letI := m
  ∃ h : CompactSpace X, letI := h
  T2Space X ∧ BorelSpace X ∧
  ∃ (S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)) (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (μ : Measure X),
    AlgebraOf T S ∧ Isometry g ∧ Readout T g μ ∧
    (∀ ν : Measure X, Readout T g ν → ν = μ) ∧
    (∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U) ∧
    Density T g μ ∧ Symmetry T g μ

def SpectrumClaim : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → ‖(T.Ω : T.H)‖ = 1 →
    ∃ (X : Type) (t : TopologicalSpace X) (m : MeasurableSpace X), Model T X t m

#print axioms SectorSpectrum.AlgebraOf
#print axioms SectorSpectrum.Readout
#print axioms SectorSpectrum.Density
#print axioms SectorSpectrum.Symmetry
#print axioms SectorSpectrum.Model
#print axioms SectorSpectrum.SpectrumClaim
end SectorSpectrum
