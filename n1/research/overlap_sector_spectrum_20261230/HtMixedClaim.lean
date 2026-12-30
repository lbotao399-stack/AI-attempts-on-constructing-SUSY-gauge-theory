import HtData

/-! Scalar entry interfaces prior to any fiberwise identification. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open GoT GoT.Theory SectorSpectrum CyclicSpectrum ChiralValues MixedVacuum
namespace SectorHeat

def JointClaim : Prop :=
  ∀ {T : Theory} {X I : Type} [TopologicalSpace X] [MeasurableSpace X] [Countable I]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
    (μ : Measure X) (U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H), Readout T g μ → Realization T g μ U →
    ∀ (B : T.U.BorelCalculus) (a : ℕ → ℝ), (∀ q, 0 ≤ a q) →
    ∀ (Y : I → ℕ → T.H) (z : I → ℂ), (∀ i, ScalarUV B a (Y i) (z i)) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ,
        ∀ i, Tendsto (fun k => coefficient (T := T) U (Y i (σ k)) x) atTop (𝓝 (z i))

def ErrorClaim : Prop :=
  ∀ {T : Theory} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
    (μ : Measure X) (U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H), Readout T g μ → Realization T g μ U →
    ∀ (B : T.U.BorelCalculus) (a : ℕ → ℝ), (∀ q, 0 ≤ a q) →
    ∀ (Y : ℕ → T.H) (z : ℂ), ScalarUV B a Y z →
      (∀ t, 0 ≤ t → ∀ q, (∫ x, ‖coefficient (T := T) U (Y q) x‖ ^ 2 ∂μ) =
        ‖U.toContinuousLinearMap.adjoint (Y q)‖ ^ 2 ∧
        ‖U.toContinuousLinearMap.adjoint (Y q)‖ ^ 2 ≤ ‖propagate B a t q (Y q)‖ ^ 2) ∧
      Tendsto (fun q => ∫ x, ‖coefficient (T := T) U (Y q) x - z‖ ^ 2 ∂μ)
        atTop (𝓝 0)

/-- Concrete free representation alternative to supplying the zero-momentum atom. -/
def VacuumComparison : Prop :=
  ∀ {T N : Theory} (B : T.U.BorelCalculus) (C : N.U.BorelCalculus)
    (a : ℕ → ℝ) (Y : ℕ → T.H) (v W : N.H), Fixed N v → ‖v‖ = 1 →
    (∀ w : N.H, Fixed N w → ∃ c : ℂ, w = c • v) →
    Tendsto (fun q => ⟪(T.Ω : T.H),Y q⟫_ℂ) atTop (𝓝 ⟪v,W⟫_ℂ) →
    (∀ t, 0 ≤ t → Tendsto (fun q => ⟪Y q,propagate B a t q (Y q)⟫_ℂ)
      atTop (𝓝 ⟪W,C.read (heat t) W⟫_ℂ)) →
    ScalarUV B a Y ⟪v,W⟫_ℂ

#print axioms SectorHeat.JointClaim
#print axioms SectorHeat.ErrorClaim
#print axioms SectorHeat.VacuumComparison
end SectorHeat
