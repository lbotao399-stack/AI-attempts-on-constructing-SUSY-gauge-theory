import AeoClaim
import FaeEnd

/-!
# The native field hypotheses imply the finite central reports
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

theorem certify {E : Euclid P} (d : Derived P E)
    (u : FieldEquations P E) (a : SectorFreeLimit P) : Certified P E := by
  obtain ⟨l,f,c,e,h,_⟩ := id d
  have b := fieldsInSectors_of_leaves l Recon.closedLeaves c u a
  refine ⟨d,b,?_⟩
  intro s C
  have k := Recon.builtLattice P E l c s
  have j : NumericalTest (P.limit s).T := fun D z =>
    (b s (e s) D z).mono fun _ t => t.1
  have q := strong s k (nullFields_of_leaves l Recon.closedLeaves c f s) (h s) j C
  exact ⟨((programme_readings d).1 s C).mpr q,q⟩

theorem grid_of_certified {E : Euclid P} (d : Certified P E) (s : Selection P.R) :
    OnGrid (P.tr.sub s.p s.c s.hp s.hc) := by
  obtain ⟨C⟩ := (d.1.2.2.2.2.2.1 s).1
  obtain ⟨F,G,_,_,k,v⟩ := (d.2.2 s C).2
  exact ⟨_,_,k,v⟩

#print axioms SourcedLimits.certify
#print axioms SourcedLimits.grid_of_certified
end SourcedLimits
