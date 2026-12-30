import SfrData
import SfrEquations
import AeoEnd

/-!
# All sectors on one reconstructed mixture use the same rank bound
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

open LatticeDag.Construct

theorem all_sectors {E : Euclid P} (l : LatticeFacts P E) (c : Chosen P E)
    (z : P.VacuumEnergyZero) (y : ∀ s, Dynamics (P.limit s).T)
    (sf : SectorFreeLimit P) (eq : FieldEquations P E) : AllSectors P := by
  have n := sector_bound l c z y sf
  have a := fieldsInSectors_of_leaves l Recon.closedLeaves c eq sf
  refine ⟨z,n,a,fun s => ?_⟩
  have b := Recon.builtLattice P E l c s
  have j : NumericalTest (P.limit s).T := fun D k => (a s (z s) D k).mono fun _ t => t.1
  refine ⟨Recon.centralMeasure _ b.spaces b.fields b.locality b.relativity,fun C => ?_⟩
  have q := strong s b (n s) (y s) j C
  obtain ⟨F,h⟩ := sectors b.spaces b.rotations b.fields b.relativity b.locality C
  have e := (batches b.spaces b.fields C ⟨F,h.1⟩).2
  exact ⟨((report_iff C).trans e).mpr ((finite_strong s b (n s) (y s) C).mp q),q⟩

theorem all_on_grid (h : AllSectors P) (s : Selection P.R) :
    OnGrid (P.tr.sub s.p s.c s.hp s.hc) := by
  obtain ⟨d,g⟩ := h.2.2.2 s
  obtain ⟨C⟩ := d
  obtain ⟨_,_,_,_,k,v⟩ := (g C).2
  exact ⟨_,_,k,v⟩

#print axioms SourcedLimits.all_sectors
#print axioms SourcedLimits.all_on_grid
end SourcedLimits
