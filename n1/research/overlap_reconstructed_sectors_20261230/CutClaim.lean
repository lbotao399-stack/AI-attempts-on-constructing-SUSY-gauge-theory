import RowClaim
import ResClaim

/-!
# One central resolution and the prescribed selected lattice limit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
namespace ReconstructedSectors
variable {T : Theory}

def FiniteStrongClaim : Prop :=
  ∀ {tr : Trajectory} {R : Renormalization tr} (s : Selection R) {G o M}, Built s.S G o M →
    (∀ n, Module.finrank ℂ ↥(LinearMap.ker M.read ⊓ Label.dim n) ≤
      Module.finrank ℂ ↥(freeNull ⊓ Label.dim n)) →
    Dynamics M.T → ∀ C : Central M.T, StrongLimit s M C ↔ FiniteTests C

def AtSelectionClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → FreeLimit P E →
    ∀ s : Selection P.R, ∀ {M}, Built s.S (E.G s) (E.o s) M → Dynamics M.T →
      ∀ C : Central M.T, FiniteTests C →
        StrongLimit s M C ∧ LatticeGap.Existence ∧ LatticeGap.Final

#print axioms ReconstructedSectors.FiniteStrongClaim
#print axioms ReconstructedSectors.AtSelectionClaim
end ReconstructedSectors
