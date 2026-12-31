import LvlClaim

/-!
# The full-mixture free limits use only the two-point comparison
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace MeanScaling

open SmoothProfiles LevelReadings VacuumTestsFree LocalVacuumTests
open SectorMoments (Width Counts)
open Function
variable {S : Schwinger} {G : Points} {o : Ops}
variable {n m : ℕ} {w : Window} {r : ℝ} {a : Levels n} {P : Fin m → Probe w}

def Mean (S : Schwinger) (o : Ops) : Prop :=
  ∀ n, ∃ (a : Levels n) (m : ℕ) (w : Window) (P : Fin m → Probe w)
    (A : Width n → Width n → ℂ),
    Counts n A ∧ ∀ i j, Tendsto (LevelReadings.second S o P a i j) atTop (𝓝 (A i j))

def LocalMean (S : Schwinger) (o : Ops) : Prop :=
  ∀ n, ∃ (a : Levels n) (R : Reference) (J : Label.dim n →ₗ[ℂ] Label)
    (O : Set E4) (w : Window) (d : ℕ),
    IsOpen O ∧ O.Nonempty ∧ O ⊆ inside w ∧ ModelsFree R J ∧
    ∀ i j : Width n, let W := SectorMoments.labels n i; let V := SectorMoments.labels n j
    ∀ f : Probe w, Admissible O d f →
      Tendsto (twoAt S o a W V f) atTop (𝓝 (twoRef R J W V f))

def MeanClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, PointFunctions P E → Derivatives P E →
    ReflectionPositivity P E → (∀ s : Selection P.R, Mean s.S (E.o s)) →
    FreeLimitLevel P E ∧ FreeLimit P E

def LocalMeanClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, PointFunctions P E → Derivatives P E →
    ReflectionPositivity P E → (∀ s : Selection P.R, LocalMean s.S (E.o s)) →
    FreeLimitLevel P E ∧ FreeLimit P E

#print axioms MeanScaling.Mean
#print axioms MeanScaling.LocalMean
#print axioms MeanScaling.MeanClaim
#print axioms MeanScaling.LocalMeanClaim
end MeanScaling
