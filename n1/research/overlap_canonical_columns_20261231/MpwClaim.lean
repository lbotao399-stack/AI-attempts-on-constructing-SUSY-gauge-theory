import MlvClaim

/-!
# Pointwise subpower bounds as limits of scalar columns
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace MeanScaling

open LevelReadings
open SectorMoments (Width labels)
variable {n m k j : ℕ} {r : ℕ → ℝ} {f g : ℕ → ℂ} {δ : ℝ}

def power (x a : ℝ) : ℂ := ((x ^ a : ℝ) : ℂ)

def Slow (r : ℕ → ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun q => power (r q) ε * f q) atTop (𝓝 0)

def SlowClaim : Prop :=
  ∀ {r : ℕ → ℝ}, (∀ q, 0 < r q) → Tendsto r atTop (𝓝 0) → ∀ f : ℕ → ℂ,
    Slow r f ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ q, ‖f q‖ ≤ C * r q ^ (-ε)

#print axioms MeanScaling.power
#print axioms MeanScaling.Slow
#print axioms MeanScaling.SlowClaim
end MeanScaling
