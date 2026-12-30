import RnkClaim
import Recon.Proof.Built

/-!
# The rank of the physical null space from a single frame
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

open LatticeGap.Xi LatticeDag.NameList LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → LatticeDag.Construct.Moves}
    {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

open Module LatticeDag.RingSplit

theorem frame_size {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
    (b : Built S G o M) (F : Frame freeM M.T) (n : ℕ) :
    freeM.d n + finrank ℂ ↥(FieldNodes.null G ⊓ Label.dim n) = finrank ℂ (Label.dim n) := by
  have k := (M.read.comp (Label.dim n).subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    finrank_comap_subtype,b.ker,← b.dim,(F.J n 0).finrank_eq] at k
  simpa only [Free.X,finrank_euclideanSpace_fin] using k

theorem fixed_sizes {E : Euclid P} (l : LatticeFacts P E) (c : Chosen P E)
    (e : P.VacuumEnergyZero) (fr : ShortDistanceFrame freeM P) (s : Selection P.R) (n : ℕ) :
    freeM.d n + finrank ℂ ↥(FieldNodes.null (E.G s) ⊓ Label.dim n) =
      finrank ℂ (Label.dim n) := by
  have b := Recon.builtLattice P E l c s
  obtain ⟨F,_⟩ := fr s (e s) b.rotations
  exact frame_size b F n

#print axioms SourcedLimits.frame_size
#print axioms SourcedLimits.fixed_sizes
end SourcedLimits
