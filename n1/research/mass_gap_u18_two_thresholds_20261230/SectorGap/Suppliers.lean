import LatticeOpen.Act
import LatticeOpen.Final
import SectorGap.Contract
import Recon.Proof.WordSpace
import Recon.Proof.PoincareAction
import Recon.Proof.RealTimeFields
import Recon.Proof.CovariantCyclic
import Recon.Proof.TubeContinuation
import Recon.Proof.Swap
import Recon.Proof.LorentzFixed
import Recon.Proof.CentralMeasure
import Recon.Proof.SectorFibres
import Recon.Proof.TubeFunction
import SectorCharge.Leaf
import OneVacuum.Leaf
import SectorRoot.Leaf
import PointForm.Product
import PointForm.Field
import LimitForm.Leaf
import SchwartzKernel.Leaves
import SchwartzKernel.Pair
import Shell.Leaf
import TorusSum.Total
import Shell.Charge
import RealFlux.Leaf
import WardReal.Leaf
import Recon.Proof.AverageClosed
import Recon.Proof.FluxNonneg
import Recon.Proof.FamilyAnalysis
import Recon.Proof.AnalyticMoment
import Recon.Proof.Partition
import Recon.Proof.FreeFacts
import Recon.Proof.ScalarStep
import Recon.Proof.RegularKernel
import Recon.Proof.ChargesFromLabels
import Recon.Proof.LatticeTranslation
import Recon.Proof.TorusTranslation
import Recon.Proof.SmallCluster
import Recon.Proof.OrderedKernel
import Recon.Proof.TotalFromCharge
import Recon.Proof.LinearDilation
import LatticeMove.Seam
import Board.Final


/-!
# Closed inputs of the pinned decomposition

These are direct uses of the pinned leaf proofs listed in the guide, with no
fresh assumptions and no change to any source declaration. In
particular disintegration, sector expansion and continuation do not
need to be taken as hypotheses in the application.
-/

open LatticeGap LatticeDag

namespace SectorGap.Suppliers

theorem fields : FieldNodes.ClosedLeaves :=
  ⟨Recon.wordSpace, Recon.poincareAction, Recon.realTimeFields,
    Recon.covariantCyclic, Recon.tubeContinuation, Recon.swap⟩

theorem vacua : VacuaLeaves :=
  ⟨Recon.lorentzFixed, Recon.centralMeasure, Recon.sectorFibres,
    SectorCharge.sectorCharges, OneVacuum.sectorVacuum, SectorRoot.localization,
    PointForm.productsConverge, PointForm.fieldAtPoint, LimitForm.limitFormBounded,
    SchwartzKernel.jointSmearing, SchwartzKernel.productsDense, Recon.tubeFunction⟩

theorem discharge : ClosedPart :=
  ⟨fields, vacua, SchwartzKernel.constantPair, Shell.localWard,
    TorusSum.torusSum, Shell.shellLimit, RealFlux.fluxAtRealTime,
    WardReal.wardAtRealTime, Recon.averageClosed⟩

theorem familyClosed : FamilyClosed :=
  ⟨Recon.fluxNonneg, Recon.analyticMoment, Recon.familyAnalysis⟩

theorem small : SmallClosed :=
  ⟨Recon.freeFacts, Recon.scalarStep, Recon.regularKernel, Recon.chargesFromLabels, Recon.totalFromCharge, Recon.linearDilation⟩

section
open GoT GoT.Theory LatticeGap.Xi BoundsSplit FieldNodes Split NameList Construct

/-- Rotation is used on the plain words, after the comparison on
ordered words. The seam and raw grid use the very same mesh. -/
theorem kernel {P : Programme} {op : Selection P.R → Moves} {D : Notes P.tr}
    {X : LatticeGap.Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}
    (grid : Grid D) (h : WordInputs P op D X n o)
    (choice : Energy.Choice P.tr) (box : Energy.BoxFlux P n) : OrderedKernel P := by
  have b := bounds_of_ordered h.renorm ⟨grid,LatticeMove.gridTranslation_raw D grid⟩
    h.contact h.filled h.reflection h.mass
  have near := near_of_ordered h.renorm h.contact h.many h.mass
  have seam := seamTranslation_of_raw grid (LatticeMove.seamTranslation_raw D grid)
    h.renorm.shift.translation
  exact Recon.orderedKernel b seam (Recon.latticeTranslation P.R)
    (wordRotation_of_ordered near (h.rotation choice box))

theorem words {P : Programme} {op : Selection P.R → Moves} {D : Notes P.tr}
    {X : LatticeGap.Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}
    (grid : Grid D) (h : WordInputs P op D X n o) : WindowLattice P op D X n o :=
  ⟨h.renorm, h.list, LatticeMove.gridTranslation_raw D grid, h.contact, h.filled, h.reflection,
    h.many, h.mass, LatticeMove.seamTranslation_raw D grid, Recon.latticeTranslation P.R, h.rotation,
    kernel grid h, h.flux, h.ward, (MomentTest.iff_covered X).mp h.pair,
    (PeriodBaire.moments_iff X).mp h.periodic,
    Recon.torusTranslation X⟩

theorem points {P : Programme} {E : Euclid P} {n : Names}
    (h : PointInputs P E n) : UV.PointFacts P E n :=
  ⟨h.labels,h.der,Board.chessboard P E⟩

theorem limit {P : Programme} {op : Selection P.R → Moves} {D : Notes P.tr}
    {X : LatticeGap.Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}
    {E : Euclid P} (l : WindowLattice P op D X n o) (facts : LatticeFacts P E)
    (chosen : Chosen P E) (w : Ordered.SeparatedWordsO P o.R E)
    (choice : Energy.Choice P.tr) (grid : Grid D) (p : UV.PointFacts P E n)
    (named : Named P n) (star : ∀ s, (E.o s).star = ρ)
    (t : TheoryInputs P E X n o) : UV.LimitData P E X n o := by
  have near := near_of_ordered l.renorm l.contact l.many l.mass
  have sep := Ordered.separatedWords_of_ordered near w
  have b := bounds_of_ordered l.renorm ⟨grid,l.translation⟩ l.contact l.filled l.reflection l.mass
  have box := Energy.boxFlux_of_formula b (Energy.fluxFormula_of_half l.list.mirror.toMirrorNames l.flux)
  have pa := (p.labels choice box).full_turn
  have outer := Recon.outerDecayHalf w facts (built facts discharge.closed chosen)
    star pa named l.list.mirror l.list.odd l.ward
  exact ⟨outer,t.loc,t.null,t.same,t.stress,t.spin,t.square,t.half,
    LatticeOpen.chargesAct facts discharge.closed chosen small.facts t.frame,
    Recon.smallCluster facts chosen sep t.expand,t.charge,t.frame,
    LatticeOpen.square_of_frame facts chosen named l.list.dims t.frame,t.expand,
    UV.mixed_to_sectors (fieldOperators_of_leaves facts fields chosen) t.ranks⟩

end

theorem decomposition : Disintegration :=
  Sectors.disintegration_of_leaves vacua.lorentz vacua.central vacua.fibres vacua.charges vacua.vacuum

theorem expansion : SectorExpansion :=
  Sectors.sectorExpansion_of_leaves vacua.localization vacua.products vacua.point vacua.form

theorem continuation : SectorContinuation :=
  Sectors.sectorContinuation_of_leaves vacua.smearing vacua.dense vacua.tube

end SectorGap.Suppliers

#print axioms SectorGap.Suppliers.fields
#print axioms SectorGap.Suppliers.vacua
#print axioms SectorGap.Suppliers.discharge
#print axioms SectorGap.Suppliers.familyClosed
#print axioms SectorGap.Suppliers.decomposition
#print axioms SectorGap.Suppliers.expansion
#print axioms SectorGap.Suppliers.continuation
#print axioms SectorGap.Suppliers.small
#print axioms SectorGap.Suppliers.kernel
#print axioms SectorGap.Suppliers.words
#print axioms SectorGap.Suppliers.points
#print axioms SectorGap.Suppliers.limit
