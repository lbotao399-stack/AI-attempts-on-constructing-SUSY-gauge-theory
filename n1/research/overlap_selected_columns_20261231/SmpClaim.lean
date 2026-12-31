import MnuReport
import CutClaim
import LfiClaim

/-!
# Simultaneous tests of free rank and separation from scalar fields
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits ReconstructedSectors Module
namespace SectorTests

def count (n : ℕ) : ℕ :=
  finrank ℂ (Label.dim n) - finrank ℂ ↥(freeNull ⊓ Label.dim n)

abbrev Coeff (n : ℕ) := Fin (count n) → ℂ

def readout (M : Mixture) {n : ℕ} (L : Coeff n →ₗ[ℂ] Label.dim n) :
    Coeff n × ℂ →ₗ[ℂ] M.T.L × ℂ :=
  (M.read.comp ((Label.dim n).subtype.comp L)).prodMap LinearMap.id

def ColumnTests (M : Mixture) (C : Central M.T) : Prop :=
  ∃ A : Set (Sample M.T), A.Countable ∧ (∀ j ∈ A, CompactSample j) ∧
    ∀ n, ∃ L : Coeff n →ₗ[ℂ] Label.dim n,
      ∀ t : Fin (count n), ∀ k, Report C A
        (fun a => readout M L (Module.finBasis ℂ (Coeff n × ℂ) a))
        (fun a => (Module.finBasis ℂ (Coeff n × ℂ) a).1 t) k

def NullBound (M : Mixture) : Prop :=
  ∀ n, finrank ℂ ↥(LinearMap.ker M.read ⊓ Label.dim n) ≤
    finrank ℂ ↥(freeNull ⊓ Label.dim n)

def ColumnClaim : Prop :=
  ∀ {S G o M}, Built S G o M → Frame freeM M.T → ∀ C : Central M.T,
    ColumnTests M C ↔ NullBound M ∧ ReportTests C

def StrongClaim : Prop :=
  ∀ {tr : Trajectory} {R : Renormalization tr} (s : Selection R) {G o M}, Built s.S G o M →
    Frame freeM M.T → Dynamics M.T → ∀ C : Central M.T,
      ColumnTests M C ↔ StrongLimit s M C

#print axioms SectorTests.count
#print axioms SectorTests.Coeff
#print axioms SectorTests.readout
#print axioms SectorTests.ColumnTests
#print axioms SectorTests.NullBound
#print axioms SectorTests.ColumnClaim
#print axioms SectorTests.StrongClaim
end SectorTests
