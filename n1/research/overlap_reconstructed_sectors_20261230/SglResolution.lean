import SglClaim
import FamEnd

/-!
# Equivalent central tests for every selection and one sufficient instance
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
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit ReconstructedSectors
namespace SourcedLimits
variable {T : Theory}

open LatticeGap.Xi LatticeDag.NameList
open LatticeDag.RingSplit.FreeModel (freeM)

theorem endpoint {P : Programme} {E : Euclid P} (l : LatticeFacts P E) (f : FreeLimit P E)
    (c : Chosen P E) (e : P.VacuumEnergyZero) (h : ∀ s, Dynamics (P.limit s).T) :
    Derived P E := by
  refine ⟨l,f,c,e,h,?_,?_⟩
  · intro s
    have b := Recon.builtLattice P E l c s
    refine ⟨Recon.centralMeasure _ b.spaces b.fields b.locality b.relativity,?_⟩
    have k (n : ℕ) : Module.finrank ℂ ↥(LinearMap.ker (P.limit s).read ⊓ Label.dim n) ≤
        Module.finrank ℂ ↥(freeNull ⊓ Label.dim n) := by
      rw [b.ker]
      exact null_bound l.points f s n
    exact finite_strong s b k (h s)
  rintro ⟨s,C,t⟩
  exact (at_selection l f s (Recon.builtLattice P E l c s) (h s) C t).2

#print axioms SourcedLimits.endpoint
end SourcedLimits
