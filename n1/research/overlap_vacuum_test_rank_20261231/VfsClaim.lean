import VfnClaim

/-!
# A bounded list of smooth probes for each finite label space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace VacuumTestsFree

open SmoothProfiles LevelReadings
open Function
open LatticeDag.Split
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window}

variable {x y : E4}
open SectorMoments (labels form Counts Width)
variable {R : Reference} {J : Label.dim n →ₗ[ℂ] Label}

abbrev Trial := (w : Window) × Probe w

def inRange (s : Finset Trial) (w : Window) : Prop :=
  ∀ i ∈ s, w.lo ≤ i.1.lo ∧ i.1.hi ≤ w.hi

def Model (R : Reference) (J : Label.dim n →ₗ[ℂ] Label) : Prop :=
  TranslationClause R.G ∧ RotationClauses R.G R.o ∧ ReflectionClauses R.S R.G R.o ∧
    (∀ V, Centered R.G (J V))

def ModelsFree (R : Reference) (J : Label.dim n →ₗ[ℂ] Label) : Prop :=
  Model R J ∧ ∀ V, J V ∈ FieldNodes.null R.G → V.val ∈ freeNull

def SelectClaim : Prop :=
  ∀ {n : ℕ} {R : Reference} {J : Label.dim n →ₗ[ℂ] Label}, Model R J →
    ∃ (m : ℕ) (w : Window) (P : Fin m → Probe w),
      m ≤ finrank ℂ (LinearMap.range (R.M.read.comp J)) ∧
      ∀ V, (∀ i, R.S 2 (PointProfiles.pairLabels R.o (J V) (J V)) (twice 1 (P i)) = 0) ↔
        J V ∈ FieldNodes.null R.G

def CountClaim : Prop :=
  ∀ {n : ℕ} {R : Reference} {J : Label.dim n →ₗ[ℂ] Label}, ModelsFree R J →
    ∃ (m : ℕ) (w : Window) (P : Fin m → Probe w),
      m ≤ finrank ℂ (LinearMap.range (R.M.read.comp J)) ∧ Counts n (referenceForm R J P)

#print axioms VacuumTestsFree.Trial
#print axioms VacuumTestsFree.inRange
#print axioms VacuumTestsFree.Model
#print axioms VacuumTestsFree.ModelsFree
#print axioms VacuumTestsFree.SelectClaim
#print axioms VacuumTestsFree.CountClaim
end VacuumTestsFree
