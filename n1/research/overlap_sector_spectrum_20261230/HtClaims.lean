import HtData

/-! Independent statements for the fixed sector and its scalar heat inputs. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open GoT GoT.Theory ChiralValues MixedVacuum SectorSpectrum CyclicSpectrum SectorRank
namespace SectorHeat

def CentralClaim : Prop :=
  ∀ {T : Theory} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
    (μ : Measure X) (U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H) (r : Readout T g μ),
    Realization T g μ U → ∀ (B : T.U.BorelCalculus) (t : ℝ), 0 ≤ t →
    letI := r.2.1
    (∀ Y : T.H, CentralTests U Y (coefficient (T := T) U Y)) ∧
    (∀ x y : T.H, ⟪x,B.read (heat t) y⟫_ℂ = ⟪B.read (heat t) x,y⟫_ℂ) ∧
    (∀ v, B.read (heat t) (U v) = U v)

def FreeLimit : Prop :=
  ∀ (ν : Measure E4) [IsFiniteMeasure ν], ν forwardConeᶜ = 0 →
    Tendsto (fun t => ∫ p, heat t p ∂ν) atTop (𝓝 (ν.real {0} : ℂ))

def AtomClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) (v Y : T.H), Fixed T v → ‖v‖ = 1 →
    (∀ w : T.H, Fixed T w → ∃ c : ℂ, w = c • v) →
    (B.μ Y).real {0} = ‖⟪v,Y⟫_ℂ‖ ^ 2

def HeatComparison : Prop :=
  ∀ {T : Theory} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
    (μ : Measure X) (U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H) (r : Readout T g μ),
    Realization T g μ U → ∀ (B : T.U.BorelCalculus) (a : ℕ → ℝ), (∀ q, 0 ≤ a q) →
    ∀ (Y : ℕ → T.H) (z : ℂ), ScalarUV B a Y z →
    letI := r.2.1
    HeatData U Y (propagate B a) (fun q => coefficient (T := T) U (Y q)) z

#print axioms SectorHeat.CentralClaim
#print axioms SectorHeat.FreeLimit
#print axioms SectorHeat.AtomClaim
#print axioms SectorHeat.HeatComparison
end SectorHeat
