import MctPower

/-!
# The matrix condition is equivalent to the full canonical-size hypothesis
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

theorem matrix : MatrixClaim := by
  intro F r p h n D
  rw [entries F p h]
  constructor
  · intro e γ k b i j
    have l := e γ.val γ.property k b i j
    simp only [letter _ γ.property] at l
    exact (check_powers p h _ _).mp l
  intro e γ a k b i j
  simp only [letter _ a]
  exact (check_powers p h _ _).mpr (e ⟨γ,a⟩ k b i j)

#print axioms MeanScaling.matrix
end MeanScaling
