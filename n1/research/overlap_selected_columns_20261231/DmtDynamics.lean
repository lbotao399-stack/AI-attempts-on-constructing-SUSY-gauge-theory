import DmtModels
import OnecGrid

/-!
# The common estimates imply dynamics before any central measurement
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



theorem dynamics (choice : Energy.Choice P.tr) (g : Grid D) (l : SmallLattice P op D X n o)
    (q : QuarterConditions P.R n) (h : CommonInputs P op D X n o) {G t}
    (th : Theories P op n o G t) :
    LatticeFacts (withLimit P t) ⟨opsOf op,G⟩ ∧ (withLimit P t).VacuumEnergyZero ∧
      ∀ s, Dynamics ((withLimit P t).limit s).T := by
  have f := common_facts choice g l q h th.toWords
  have k : LatticeFacts (withLimit P t) ⟨opsOf op,G⟩ :=
    ⟨f.points,f.trans,f.rot,f.der,f.refl,f.bound⟩
  have lr := h.latticeRotations G th.toWords choice (box_flux g l) q.maps
  have rot := labels_of_quarter choice g l th.words th.smooth lr
  have fr := (FrameRotation.frame _).mp (h.fixedFrame G t th)
  have act := LatticeOpen.chargesAct k Recon.closedLeaves th.chosen Recon.freeFacts fr
  have nc := LatticeOpen.square_of_frame (P := withLimit P t) (E := ⟨opsOf op,G⟩) k
    th.chosen th.named l.list.dims fr
  have cur := spin_of_quarter (P := withLimit P t) (E := ⟨opsOf op,G⟩)
    k Recon.closedLeaves th.chosen th.named l.list.dims ⟨lr.quarter,lr.reflected⟩ q.current
    (h.halfMultiplet G t th) fr
  have e : Estimates (withLimit P t) ⟨opsOf op,G⟩ (auxOf X t) n (fieldsOf o t) :=
    ⟨h.periodicDerivative G t th,h.nullInP G t th,h.sameExpansion G t th,
      h.stressWard G t th,cur,h.rSquareHalf G t th,h.halfMultiplet G t th,
      act,h.runningWitness G t th,h.latticeCharge G t th,fr,nc,h.expansionBound G t th⟩
  exact ⟨k,obtain_dynamics (P := withLimit P t) choice g (l.withLimit t)
    th.words ⟨rot.full_turn,rot.reflected⟩ k th.chosen th.named th.supplied e⟩

#print axioms SectorTests.dynamics
end SectorTests
