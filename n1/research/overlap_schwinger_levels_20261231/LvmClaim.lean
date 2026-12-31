import LvwClaim
import SsmClaim

/-!
# Schwinger estimates with canonical sizes in the multi-index convention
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

structure Levels (n : ℕ) where
  r : ℕ → ℝ
  T : ℕ → Components n
  pos : ∀ q, 0 < r q
  zero : Tendsto r atTop (𝓝 0)
  size : CanonicalSizeLevel r T

def second (S : Schwinger) (o : Ops) (P : Fin m → Probe w) (s : Levels n)
    (i j : Width n) (q : ℕ) : ℂ :=
  twoLevel S o P (s.r q) (s.T q) (SectorMoments.labels n i) (SectorMoments.labels n j)

def fourth (S : Schwinger) (o : Ops) (P : Fin m → Probe w) (s : Levels n)
    (i j : Width n) (d : ℝ) (q : ℕ) : ℝ :=
  (fourLevel S o P (s.r q) (w.hi + d) (s.T q) (SectorMoments.labels n i)
    (SectorMoments.labels n j)).re

def Estimates (S : Schwinger) (o : Ops) : Prop :=
  ∀ n, ∃ (m : ℕ) (w : Window) (P : Fin m → Probe w) (s : Levels n) (A : Width n → Width n → ℂ),
    Counts n A ∧ ∀ i j, Tendsto (second S o P s i j) atTop (𝓝 (A i j)) ∧
      PointProfiles.Close (fourth S o P s i j) (A i j)

def ReduceClaim : Prop :=
  ∀ {S : Schwinger} {G : Points} {o : Ops}, PointClauses S G o → ReflectionClauses S G o →
    DerivativeClause G o → Estimates S o → SmoothProfiles.Measurements S o

def SectorClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → Chosen P E →
    (∀ s : Selection P.R, Estimates s.S (E.o s)) → SectorFreeLimit P

#print axioms LevelReadings.Levels
#print axioms LevelReadings.second
#print axioms LevelReadings.fourth
#print axioms LevelReadings.Estimates
#print axioms LevelReadings.ReduceClaim
#print axioms LevelReadings.SectorClaim
end LevelReadings
