import DmtData
import Recon.Compose.QuarterRoot
import SfrLattice

/-!
# Lattice facts from common inputs before the test of a single selection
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


theorem common_lattice (g : Grid D) (r : OneMap.Renorm X D) (m : ListConditions n)
    (c : Ordered.Contact D o) (a : Ordered.MassComparisonO o.R o.z (o.notes D))
    (h : CommonInputs P op D X n o) : SmallLattice P op D X n o :=
  small_lattice g (with_kernel_family g
    ⟨r,m,c,h.filledCells,h.reflectionPositive,h.manyFields,a,h.wordRotation,
      h.fluxFormula,h.wardBeside,h.twistedPair,h.periodicEstimate⟩)

theorem common_facts (choice : Energy.Choice P.tr) (g : Grid D)
    (l : SmallLattice P op D X n o) (q : QuarterConditions P.R n)
    (h : CommonInputs P op D X n o) {G : Selection P.R → Points}
    (e : LatticeOpen.Words P op o G) : LatticeFacts P ⟨opsOf op,G⟩ := by
  have d := supply_mesh (lattice_data choice g l)
  obtain ⟨b,m,u⟩ := torus d
  have t := near_of_ordered l.renorm l.contact l.many l.mass
  have w := Ordered.separatedWords_of_ordered t e.words
  have lr := h.latticeRotations G e choice (box_flux g l) q.maps
  have r := labels_of_quarter choice g l e.words e.smooth lr
  have c := turns_of_words choice g l e.words e.smooth
  have v := adjoint_ops op G (l.renorm.reflection 0)
  have θ : ∀ V, D.θ 0 (Symmetry.lpar V) = Symmetry.lpar (D.θ 0 V) := fun V => by
    rw [l.renorm.reflection,l.renorm.reflection,Symmetry.lrefl_lpar]
  have pt := pointFunctions w e.smooth l.renorm.fields r.full_turn
  have tr := translations b d.mesh pt
  have rot := rotations_of_labels b d.mesh θ pt v c r
  have refl := reflectionPositivity b u d.mesh v pt rot
  exact facts b l.renorm.shift.translation v pt tr rot (h.derivatives G e) refl m

#print axioms SectorTests.common_lattice
#print axioms SectorTests.common_facts
end SectorTests
