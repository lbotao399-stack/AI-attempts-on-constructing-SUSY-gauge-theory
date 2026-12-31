import MpwClaim

/-!
# Finite coordinates for every dimension and derivative order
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

structure Retractions where
  back : ∀ k, Label →ₗ[ℂ] Label.dim k
  fixes : ∀ k, (back k).comp (Label.dim k).subtype = LinearMap.id

def cut (F : Retractions) (k : ℕ) : Label →ₗ[ℂ] Label :=
  (Label.dim k).subtype.comp (F.back k)

def slice (F : Retractions) : ℕ → Label →ₗ[ℂ] Label
  | 0 => cut F 0
  | k+1 => cut F (k+1) - cut F k

def coeff (F : Retractions) (k : ℕ) (i : Width k) : Label →ₗ[ℂ] ℂ :=
  ((labels k).coord i).comp ((F.back k).comp (slice F k))

def degree (γ : LevelReadings.Index) (k : ℕ) : ℝ :=
  (k : ℝ) / 2 + order γ - 4

def Entries (F : Retractions) (r : ℕ → ℝ) (T : ℕ → Components n) : Prop :=
  ∀ γ ∈ multi n, ∀ k ≤ n - 2 * order γ, ∀ (i : Width k) (j : Width n),
    Slow r (fun q => power (r q) (-(degree γ k)) *
      coeff F k i (T q γ (labels n j)))

def RetractionClaim : Prop := Nonempty Retractions

def EntriesClaim : Prop :=
  ∀ (F : Retractions) {r : ℕ → ℝ}, (∀ q, 0 < r q) → Tendsto r atTop (𝓝 0) →
    ∀ {n : ℕ} {T : ℕ → Components n}, CanonicalSizeLevel r T ↔ Entries F r T

#print axioms MeanScaling.Retractions
#print axioms MeanScaling.cut
#print axioms MeanScaling.slice
#print axioms MeanScaling.coeff
#print axioms MeanScaling.degree
#print axioms MeanScaling.Entries
#print axioms MeanScaling.RetractionClaim
#print axioms MeanScaling.EntriesClaim
end MeanScaling
