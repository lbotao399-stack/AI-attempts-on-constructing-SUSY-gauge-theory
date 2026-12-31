import HmtClaim
import AmCompSpec

/-!
# Euclidean time limits on the full fixed space and on a vacuum line
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace HeatLimit

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {U : PoincareRep H} {κ : ℝ → Test}

def Projects (U : PoincareRep H) (v w : H) : Prop :=
  (∀ y, U.trans y w = w) ∧ ∀ u, (∀ y, U.trans y u = u) → ⟪u,w⟫_ℂ = ⟪u,v⟫_ℂ

def HeatClaim : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : PoincareRep H} {κ : ℝ → Test}, U.SpectrumIn forwardCone → Recon.IsHeat κ →
    ∀ {v w : H}, Projects U v w →
      Tendsto (fun t => Band.smear U (κ t) v) atTop (𝓝 w)

def LineClaim : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : PoincareRep H} {κ : ℝ → Test} {Ω : H},
    U.SpectrumIn forwardCone → Recon.IsHeat κ → ‖Ω‖ = 1 →
    (∀ x, U.trans x Ω = Ω) → (∀ w, (∀ x, U.trans x w = w) → w ∈ Submodule.span ℂ {Ω}) →
    ∀ v, Tendsto (fun t => Band.smear U (κ t) v) atTop (𝓝 (⟪Ω,v⟫_ℂ • Ω))

#print axioms HeatLimit.Projects
#print axioms HeatLimit.HeatClaim
#print axioms HeatLimit.LineClaim
end HeatLimit
