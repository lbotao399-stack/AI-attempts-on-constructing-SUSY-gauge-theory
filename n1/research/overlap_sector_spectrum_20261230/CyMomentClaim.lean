import CyClaim

/-!
# A single compact model for all chiral moments
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
namespace CyclicSpectrum
variable {T : Theory}

def Equations (T : Theory) {X : Type} [MeasurableSpace X]
    (μ : Measure X) (D : (E4 → ℂ) → Module.End ℂ T.U.smooth)
    (φ : T.L → X → ℂ) (w : Set X → T.H) : Prop :=
  ∀ {n : ℕ} (V : Fin n → T.L), (∀ i, Chiral T (V i)) →
    FiberKernels T μ D V w (fun t _ => ∏ i, φ (V i) t) ∧
    (∃ F, Reconstructs T D V (T.Ω : T.H) T.Ω F) ∧
    (∀ F, Reconstructs T D V (T.Ω : T.H) T.Ω F → ∀ x : Fin n → E4,
      Function.Injective x → F x = ∫ t, ∏ i, φ (V i) t ∂μ) ∧
    ∀ F, FiberKernels T μ D V w F →
      (∀ A, MeasurableSet A → ∀ x : Fin n → E4, Function.Injective x →
        ∫ t in A, F t x ∂μ = ∫ t in A, ∏ i, φ (V i) t ∂μ) ∧
      (∀ᵐ t ∂μ, ∀ x : Fin n → E4, Function.Injective x → F t x = ∏ i, φ (V i) t)

def ContinuousValues (T : Theory) {X : Type} [TopologicalSpace X]
    (z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)) (φ : T.L → X → ℂ) : Prop :=
  ∃ η : T.L →ₗ[ℂ] C(X,ℂ), (∀ V x, φ V x = η V x) ∧
    (∀ V, Continuous (φ V)) ∧ ∀ V x, ‖φ V x‖ ≤ ‖z V‖

def Integrated (T : Theory) (X : Type) (t : TopologicalSpace X) (m : MeasurableSpace X) : Prop :=
  letI := t
  letI := m
  ∃ h : CompactSpace X, letI := h
  T2Space X ∧ BorelSpace X ∧
  ∃ (S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)) (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (μ : Measure X),
    AlgebraOf T S ∧ Isometry g ∧ Readout T g μ ∧
    (∀ ν : Measure X, Readout T g ν → ν = μ) ∧
    (∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U) ∧
    Density T g μ ∧ Symmetry T g μ ∧ (∃! U, Realization T g μ U) ∧
    ∃ (E : T.H → T.U.smooth) (z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H))
      (B : T.U.BorelCalculus) (D : (E4 → ℂ) → Module.End ℂ T.U.smooth), ∃ φ J w,
      Projection T E ∧ Values T E z ∧ Realizes B D ∧ Implements T g z φ ∧
      Coordinates T μ z φ J w ∧ ContinuousValues T z φ ∧ Equations T μ D φ w

def MomentClaim : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → ‖(T.Ω : T.H)‖ = 1 →
    ChargeLift.Data T → T.a ≠ 0 → EnergyBound T → Spin T →
    ∃ (X : Type) (t : TopologicalSpace X) (m : MeasurableSpace X), Integrated T X t m

#print axioms CyclicSpectrum.Equations
#print axioms CyclicSpectrum.ContinuousValues
#print axioms CyclicSpectrum.Integrated
#print axioms CyclicSpectrum.MomentClaim
end CyclicSpectrum
