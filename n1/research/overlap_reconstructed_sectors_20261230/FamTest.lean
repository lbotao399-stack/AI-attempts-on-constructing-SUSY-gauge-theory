import QntClaim
import StressSamples.Perturb

/-!
# Fix the countable stress tests for all selections before choosing an energy-zero mixture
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
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit
namespace ReconstructedSectors
variable {T : Theory}

open LatticeGap.U13 StressReadings StressSamples

def StressClaim : Prop :=
  ∀ {P : Programme} {op D X o}, OrderedData P op D X o →
    Nonempty (Selection P.R) ∧
    ∃ G, Recognized P op o G ∧
      let E := euclidean (P := P) op G
      PointTests P E → ∀ {n}, PhysicalData P E X o n →
        ∃ (S : ∀ s, Sampling (P.limit s).T) (r : ∀ s, (P.limit s).T.L → Label)
          (e : ∀ s, Places (S s) ↪ ℕ) (j : ∀ s, Slot (S s) ↪ ℕ),
          (∀ s, Function.RightInverse (r s) (P.limit s).read) ∧
          ∀ s, EnergyZero (P.limit s).T →
            ArbitrarilyLate (fun i N => OneReport (S s) (j s) (menu P s (S s) (r s) (e s) i N)) →
            ∀ C : Central (P.limit s).T, FiniteTests C →
              StrongLimit s (P.limit s) C ∧ LatticeGap.Existence ∧ LatticeGap.Final

#print axioms ReconstructedSectors.StressClaim
end ReconstructedSectors
