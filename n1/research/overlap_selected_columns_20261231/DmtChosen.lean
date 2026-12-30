import DmtDynamics

/-!
# One measured central spectrum yields the selected grid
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



theorem measured : MeasuredClaim := by
  intro P op D X n o choice g r m q c a h
  have l := common_lattice g r m c a h.toCommonInputs
  obtain ⟨_,G,t,th⟩ := models choice g l q h.toCommonInputs
  obtain ⟨k,z,y⟩ := dynamics choice g l q h.toCommonInputs th
  exact grid (P := withLimit P t) k th.chosen z y (h.fixedFrame G t th) (h.oneTest G t th)

#print axioms SectorTests.measured
end SectorTests
