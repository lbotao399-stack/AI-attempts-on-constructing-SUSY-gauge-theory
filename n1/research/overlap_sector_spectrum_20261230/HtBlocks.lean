import HtData

/-! The same sector conclusion with a common central embedding and heat evolution.
The test-specific two-field vector may depend on the scale and both indices. -/
noncomputable section
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace
open GoT GoT.Theory SectorRank SectorSpectrum CyclicSpectrum
namespace SectorHeat

variable {T : Theory} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
  (U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H) (B : T.U.BorelCalculus) (scale : ℕ → ℝ)
  (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (H : Ω → Type) [∀ ω, NormedAddCommGroup (H ω)] [∀ ω, InnerProductSpace ℂ (H ω)]

/-- Free null-space dimension, sharp-time annihilation and the UV scalar estimates.
The profile type can be uncountable. The change of variables can depend on the scale. -/
def FieldUV {Q : Type} [AddCommGroup Q] [Module ℂ Q]
    {W : Ω → Type} [∀ ω, AddCommGroup (W ω)] [∀ ω, Module ℂ (W ω)]
    (φ : ∀ ω, Q →ₗ[ℂ] W ω) : Prop :=
  ∃ (V : Type) (_add : AddCommGroup V) (_mod : Module ℂ V) (_fin : FiniteDimensional ℂ V)
    (A : Type) (π : V →ₗ[ℂ] Q) (I : ℕ → V ≃ₗ[ℂ] V)
    (F : A → V →ₗ[ℂ] E) (X : ℕ → ∀ ω, A → V →ₗ[ℂ] H ω),
    Function.Surjective π ∧
    finrank ℂ (LinearMap.ker π) = finrank ℂ (nullSpace F) ∧
    (∀ q a, ∀ᵐ ω ∂μ, ∀ v, φ ω (π (I q v)) = 0 → X q ω a v = 0) ∧
    ∀ a i j, Compared (T := T) U B scale
      (fun q ω => ⟪X q ω a (finBasis ℂ V i), X q ω a (finBasis ℂ V j)⟫_ℂ)
      ⟪F a (finBasis ℂ V i), F a (finBasis ℂ V j)⟫_ℂ

/-- Arbitrarily large independent free families, compared entrywise to
sector vectors. No independence or dimension bound is assumed in a sector. -/
def ModesUV : Prop :=
  ∀ n : ℕ, ∃ (v : Fin n → E) (y : ℕ → ∀ ω, Fin n → H ω),
    LinearIndependent ℂ v ∧
    ∀ i j, Compared (T := T) U B scale (fun q ω => ⟪y q ω i, y q ω j⟫_ℂ) ⟪v i,v j⟫_ℂ

def SectorClaim : Prop :=
  ∀ {T : Theory} {Ω D : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [Countable D]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(Ω,ℂ))
    (μ : Measure Ω) (U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H), Readout T g μ → Realization T g μ U →
    ∀ (B : T.U.BorelCalculus) (scale : ℕ → ℝ), (∀ q, 0 ≤ scale q) →
    ∀ (E : Bool → Type) [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℂ (E p)]
    (H : Bool → Ω → Type) [∀ p ω, NormedAddCommGroup (H p ω)]
    [∀ p ω, InnerProductSpace ℂ (H p ω)]
    (Q : D → Bool → Type) [∀ d p, AddCommGroup (Q d p)] [∀ d p, Module ℂ (Q d p)]
    (W : D → Bool → Ω → Type) [∀ d p ω, AddCommGroup (W d p ω)]
    [∀ d p ω, Module ℂ (W d p ω)] (φ : ∀ d p ω, Q d p →ₗ[ℂ] W d p ω),
    (∀ d p, FieldUV μ U B scale (E p) (H p) (φ d p)) →
    (∀ p, ModesUV μ U B scale (E p) (H p)) →
    ∀ᵐ ω ∂μ, (∀ d p, Function.Injective (φ d p ω)) ∧
      ∀ p, ¬ FiniteDimensional ℂ (H p ω)

#print axioms SectorHeat.FieldUV
#print axioms SectorHeat.ModesUV
#print axioms SectorHeat.SectorClaim
end SectorHeat
