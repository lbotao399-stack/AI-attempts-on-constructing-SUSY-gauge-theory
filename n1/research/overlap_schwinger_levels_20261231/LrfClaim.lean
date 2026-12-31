import LvmClaim
import LchClaim

/-!
# Fixed-distance comparisons with a single reference Schwinger functional
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace LevelReadings

open SmoothProfiles
open scoped BigOperators
open Function
variable {r d : ℝ} {w : Window} {m n k : ℕ}
variable {S : Schwinger} {G : Points} {o : Ops}
open SectorMoments (Width Counts)
open SectorMoments (labels)

structure Reference where
  S : Schwinger
  G : Points
  o : Ops
  M : Mixture
  points : PointClauses S G o
  built : Built S G o M
  unique : VacuumUnique M.T

def referenceForm (R : Reference) (J : Label.dim n →ₗ[ℂ] Label)
    (P : Fin m → Probe w) (i j : Width n) : ℂ :=
  twoTest R.S R.o P 1 (J (labels n i)) (J (labels n j))

def Matches (S : Schwinger) (o : Ops) (a : Levels n) (R : Reference)
    (J : Label.dim n →ₗ[ℂ] Label) (P : Fin m → Probe w) : Prop :=
  ∀ i j : Width n,
    Tendsto (second S o P a i j) atTop (𝓝 (referenceForm R J P i j)) ∧
    ∀ k : ℕ, HeatLimit.Upper (fourth S o P a i j ((k:ℝ)+1))
      (fourTest R.S R.o P 1 (w.hi+((k:ℝ)+1)) (J (labels n i)) (J (labels n j))).re

def FixedTests (S : Schwinger) (o : Ops) : Prop :=
  ∀ n, ∃ (a : Levels n) (R : Reference) (J : Label.dim n →ₗ[ℂ] Label)
    (m : ℕ) (w : Window) (P : Fin m → Probe w),
    Counts n (referenceForm R J P) ∧ Matches S o a R J P

def FixedClaim : Prop :=
  ∀ {S : Schwinger} {o : Ops}, FixedTests S o → Estimates S o

def ReferenceSectorClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → Chosen P E →
    (∀ s : Selection P.R, FixedTests s.S (E.o s)) → SectorFreeLimit P

#print axioms LevelReadings.Reference
#print axioms LevelReadings.referenceForm
#print axioms LevelReadings.Matches
#print axioms LevelReadings.FixedTests
#print axioms LevelReadings.FixedClaim
#print axioms LevelReadings.ReferenceSectorClaim
end LevelReadings
