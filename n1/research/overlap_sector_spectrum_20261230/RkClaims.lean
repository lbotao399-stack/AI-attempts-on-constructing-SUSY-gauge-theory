import RkData

/-!
# Independent statement of the sector rank theorem

A degree is any element of a countable type. Bool indexes parity. V is the
unreduced coefficient space and π presents its quotient Q. W can be any
space of sector fields, including linear maps on a common test domain.
-/
noncomputable section
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace
namespace SectorRank

def CommonLimit : Prop :=
  ∀ {Ω J : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [Countable J]
    (f : J → ℕ → Ω → ℂ) (z : J → ℂ), (∀ i, Moments μ (f i) (z i)) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun k => f i (σ k) ω) atTop (𝓝 (z i))

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
  (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (H : Ω → Type) [∀ ω, NormedAddCommGroup (H ω)] [∀ ω, InnerProductSpace ℂ (H ω)]

/-- Free null-space dimension, sharp-time annihilation and the UV scalar estimates.
The profile type can be uncountable. The change of variables can depend on the scale. -/
def FieldInput {Q : Type} [AddCommGroup Q] [Module ℂ Q]
    {W : Ω → Type} [∀ ω, AddCommGroup (W ω)] [∀ ω, Module ℂ (W ω)]
    (φ : ∀ ω, Q →ₗ[ℂ] W ω) : Prop :=
  ∃ (V : Type) (_add : AddCommGroup V) (_mod : Module ℂ V) (_fin : FiniteDimensional ℂ V)
    (A : Type) (π : V →ₗ[ℂ] Q) (I : ℕ → V ≃ₗ[ℂ] V)
    (F : A → V →ₗ[ℂ] E) (X : ℕ → ∀ ω, A → V →ₗ[ℂ] H ω),
    Function.Surjective π ∧
    finrank ℂ (LinearMap.ker π) = finrank ℂ (nullSpace F) ∧
    (∀ q a, ∀ᵐ ω ∂μ, ∀ v, φ ω (π (I q v)) = 0 → X q ω a v = 0) ∧
    ∀ a i j, Moments μ
      (fun q ω => ⟪X q ω a (finBasis ℂ V i), X q ω a (finBasis ℂ V j)⟫_ℂ)
      ⟪F a (finBasis ℂ V i), F a (finBasis ℂ V j)⟫_ℂ

/-- Arbitrarily large independent free families, compared entrywise to
sector vectors. No independence or dimension bound is assumed in a sector. -/
def ModeInput : Prop :=
  ∀ n : ℕ, ∃ (v : Fin n → E) (y : ℕ → ∀ ω, Fin n → H ω),
    LinearIndependent ℂ v ∧
    ∀ i j, Moments μ (fun q ω => ⟪y q ω i, y q ω j⟫_ℂ) ⟪v i,v j⟫_ℂ

def Theorem5 : Prop :=
  ∀ {Ω D : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [Countable D]
    (E : Bool → Type) [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℂ (E p)]
    (H : Bool → Ω → Type) [∀ p ω, NormedAddCommGroup (H p ω)]
    [∀ p ω, InnerProductSpace ℂ (H p ω)]
    (Q : D → Bool → Type) [∀ d p, AddCommGroup (Q d p)] [∀ d p, Module ℂ (Q d p)]
    (W : D → Bool → Ω → Type) [∀ d p ω, AddCommGroup (W d p ω)]
    [∀ d p ω, Module ℂ (W d p ω)] (φ : ∀ d p ω, Q d p →ₗ[ℂ] W d p ω),
    (∀ d p, FieldInput μ (E p) (H p) (φ d p)) →
    (∀ p, ModeInput μ (E p) (H p)) →
    ∀ᵐ ω ∂μ, (∀ d p, Function.Injective (φ d p ω)) ∧
      ∀ p, ¬ FiniteDimensional ℂ (H p ω)

#print axioms SectorRank.CommonLimit
#print axioms SectorRank.FieldInput
#print axioms SectorRank.ModeInput
#print axioms SectorRank.Theorem5
end SectorRank
