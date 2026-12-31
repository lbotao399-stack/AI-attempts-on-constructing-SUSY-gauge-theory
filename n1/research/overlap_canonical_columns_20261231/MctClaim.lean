import MlyClaim

/-!
# A countable test on the actual finite columns at each scale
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
variable {γ : LevelReadings.Index} {T : ℕ → Components n}
variable {F : Retractions}

abbrev Table (n : ℕ) := (γ : ↥(multi n)) → Width n → Label.dim (n - 2 * order γ.val)

def atIndex (D : Table n) (γ : LevelReadings.Index) (i : Width n) :
    Label.dim (n - 2 * order γ) :=
  if h : γ ∈ multi n then D ⟨γ,h⟩ i else 0

def maps (D : Table n) : Components n :=
  fun γ => (labels n).constr ℂ (atIndex D γ)

def MatrixLimits (F : Retractions) (r : ℕ → ℝ) (D : ℕ → Table n) : Prop :=
  ∀ γ : ↥(multi n), ∀ k ≤ n - 2 * order γ.val, ∀ (i : Width k) (j : Width n) (t : ℕ),
    Tendsto (fun q => power (r q) (1 / ((t:ℝ)+1) - degree γ.val k) *
      coeff F k i (D q γ j)) atTop (𝓝 0)

def MatrixClaim : Prop :=
  ∀ (F : Retractions) {r : ℕ → ℝ}, (∀ q, 0 < r q) → Tendsto r atTop (𝓝 0) →
    ∀ {n : ℕ} {D : ℕ → Table n},
    CanonicalSizeLevel r (fun q => maps (D q)) ↔ MatrixLimits F r D

#print axioms MeanScaling.Table
#print axioms MeanScaling.atIndex
#print axioms MeanScaling.maps
#print axioms MeanScaling.MatrixLimits
#print axioms MeanScaling.MatrixClaim
end MeanScaling
