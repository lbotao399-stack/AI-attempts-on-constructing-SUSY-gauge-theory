import RawClaim
import ResClaim

/-!
# A single stage of the lattice construction suffices for the final implication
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

def CommonClaim : Prop :=
  ∀ {P : Programme} {op D X o}, Large P op D X o →
    Nonempty (Selection P.R) ∧
    ∃ G, Recognized P op o G ∧
      (PointTests P (euclidean (P := P) op G) →
        ∃ M : Selection P.R → Mixture,
          (∀ s, Built s.S (G s) (op s).ops (M s) ∧ Laws (M s).T ∧ Spectrum (M s).T ∧
            FieldInjective (M s).T ∧ Nonempty (Central (M s).T) ∧
              ∀ C : Central (M s).T, ∃ F, Selected s (M s) C F) ∧
          ∀ s, Dynamics (M s).T → NumericalTest (M s).T →
            (∀ C : Central (M s).T, StrongLimit s (M s) C) ∧ LatticeGap.Existence ∧ LatticeGap.Final)

#print axioms ReconstructedSectors.CommonClaim
end ReconstructedSectors
