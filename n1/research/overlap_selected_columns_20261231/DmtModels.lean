import DmtFacts
import SglChoice

/-!
# Making the selection and reconstruction nonempty
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits ReconstructedSectors Module
namespace SectorTests

open GoT GoT.Theory LatticeDag.Sectors LatticeDag.Split LatticeDag.Construct
open LatticeDag.BoundsSplit ReconstructedSectors LatticeGap.Xi LatticeDag.NameList LatticeOpen

open LatticeDag.FieldNodes SourcedLimits LinearJets LatticeDag.RingSplit.FreeModel

open Recon.Quarter

open FrameRotation

variable {P : Programme} {op : Selection P.R → LatticeDag.Construct.Moves}
    {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}


theorem models (choice : Energy.Choice P.tr) (g : Grid D) (l : SmallLattice P op D X n o)
    (q : QuarterConditions P.R n) (h : CommonInputs P op D X n o) :
    Nonempty (Selection P.R) ∧ ∃ G t, Theories P op n o G t := by
  have d := supply_mesh (lattice_data choice g l)
  obtain ⟨b,_,_⟩ := torus d
  have t := near_of_ordered l.renorm l.contact l.many l.mass
  obtain ⟨G,w,a,_⟩ := words_of_rotation (fun s => (op s).ops) l.renorm.fields
    (wordRotation_of_ordered t d.turns) d.kernel
  have e : LatticeOpen.Words P op o G := ⟨separatedWordsO t w,a⟩
  have f := common_facts choice g l q h e
  have r := labels_of_quarter choice g l e.words e.smooth
    (h.latticeRotations G e choice (box_flux g l) q.maps)
  obtain ⟨j,k,v,u⟩ := choose_models l ⟨e.words,e.smooth⟩ r f
  exact ⟨selection_of_leaves b,G,j,e,k,v,u⟩

#print axioms SectorTests.models
end SectorTests
