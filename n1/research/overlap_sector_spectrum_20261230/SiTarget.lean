import SiPairs

/-!
# A measure-preserving fourth-order symmetry and a criterion for inequivalence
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

def Signs {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (f : C(X,ℂ)) (σ : X ≃ₜ X) : Prop :=
  MeasurePreserving σ μ μ ∧ MeasurePreserving σ.symm μ μ ∧
  (∀ x, σ (σ (σ (σ x))) = x) ∧ (∀ x, f (σ x) = -f x) ∧
  (∀ n : ℕ, Odd n → ∫ x, f x ^ n ∂μ = 0) ∧
  (∀ m n : ℕ, Odd (m+n) → ∫ x, conj (f x ^ m) * f x ^ n ∂μ = 0) ∧
  (0 < μ {x | f x ≠ 0} →
    (∃ A B, Exchange μ f σ A B ∧ A ∪ B = {x | f x ≠ 0}) ∧
    (∃ A B, Exchange μ f σ A B ∧ IsOpen A ∧ IsOpen B) ∧
    (∀ N : Set X, μ N = 0 → ∃ x, x ∉ N ∧ σ x ∉ N ∧ x ≠ σ x ∧
      f x ≠ 0 ∧ f (σ x) ≠ 0 ∧ f x ≠ f (σ x)) ∧
    ∀ P : X → Theory, (∀ᵐ x ∂μ, PureValue (P x) (f x)) →
      ∃ A B, MeasurableSet A ∧ MeasurableSet B ∧ Disjoint A B ∧
        0 < μ A ∧ μ A = μ B ∧ ∀ x ∈ A, ∀ y ∈ B,
          f x ≠ f y ∧ DisjointFields (P x) (P y) ∧ DisjointFields (P y) (P x))

def Output (T : Theory) {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
    (μ : Measure X) (M : Submodule ℂ T.L) (γ : T.L → T.L) : Prop :=
  ∃ (G : T.H ≃ₗᵢ[ℂ] T.H) (E : T.H → T.U.smooth)
    (z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)) (ρ : T.L →ₗ[ℂ] C(X,ℂ)) (σ : X ≃ₜ X),
    Implements T M γ G ∧ Projection T E ∧ Values T E z ∧ FieldMap T g z ρ ∧
    Induces T g G σ ∧ (∀ V ∈ M, ∀ x, ρ V (σ x) = ρ (γ V) x) ∧
    (∀ V, (∀ x, ‖ρ V x‖ ≤ ‖z V‖ ∧ ρ (T.star V) x = conj (ρ V x)) ∧
      (∀ n : ℕ, ∫ x, ρ V x ^ n ∂μ = ⟪(T.Ω : T.H),(z V ^ n) T.Ω⟫_ℂ) ∧
      (∫ x, ‖ρ V x‖ ^ 2 ∂μ = ‖z V T.Ω‖ ^ 2) ∧
      (z V ≠ 0 ↔ 0 < μ {x | ρ V x ≠ 0})) ∧
    Signs μ (ρ T.φ) σ

def SignClaim : Prop :=
  ∀ {T : Theory} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (μ : Measure X),
    AlgebraOf T S → Isometry g → Readout T g μ → Symmetry T g μ →
    ∀ {M : Submodule ℂ T.L} {ι : Type} {V : ι → T.L} {k : ι → ℤ}
    {γ : Module.End ℂ T.L}, Seed T → Graded T → Charges T M V k γ → Total T M →
    Invariance T M γ → EnergyBound T → Output T g μ M γ

def SignedModel (T : Theory) (M : Submodule ℂ T.L) (γ : T.L → T.L)
    (X : Type) (t : TopologicalSpace X) (m : MeasurableSpace X) : Prop :=
  letI := t
  letI := m
  ∃ h : CompactSpace X, letI := h
  T2Space X ∧ BorelSpace X ∧
  ∃ (S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)) (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (μ : Measure X),
    AlgebraOf T S ∧ Isometry g ∧ Readout T g μ ∧
    (∀ ν : Measure X, Readout T g ν → ν = μ) ∧
    (∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U) ∧
    SectorSpectrum.Density T g μ ∧ Symmetry T g μ ∧ Output T g μ M γ

def ModelClaim : Prop :=
  ∀ {T : Theory} {M : Submodule ℂ T.L} {ι : Type} {V : ι → T.L} {k : ι → ℤ}
    {γ : Module.End ℂ T.L}, Seed T → Graded T → Charges T M V k γ → Total T M →
    Invariance T M γ → EnergyBound T →
    ∀ {X : Type} {t : TopologicalSpace X} {m : MeasurableSpace X},
    SectorSpectrum.Model T X t m → SignedModel T M γ X t m

def FromSpectrum : Prop :=
  SpectrumClaim → ∀ {T : Theory} {M : Submodule ℂ T.L} {ι : Type} {V : ι → T.L}
    {k : ι → ℤ} {γ : Module.End ℂ T.L}, Seed T → Graded T → ‖(T.Ω : T.H)‖ = 1 →
    Charges T M V k γ → Total T M → Invariance T M γ → EnergyBound T →
    ∃ (X : Type) (t : TopologicalSpace X) (m : MeasurableSpace X), SignedModel T M γ X t m

#print axioms SectorSign.Signs
#print axioms SectorSign.Output
#print axioms SectorSign.SignClaim
#print axioms SectorSign.SignedModel
#print axioms SectorSign.ModelClaim
#print axioms SectorSign.FromSpectrum
end SectorSign
