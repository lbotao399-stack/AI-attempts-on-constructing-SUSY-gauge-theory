import PrsData
import PscEnd
import DmtFacts
import QtfRestore

/-!
# Restore the original sector input for every compatible choice of reconstruction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace PointProfiles

open GoT GoT.Theory LatticeDag.Sectors LatticeDag.Split LatticeDag.Construct
open LatticeDag.BoundsSplit ReconstructedSectors LatticeGap.Xi LatticeDag.NameList LatticeOpen

open LatticeDag.FieldNodes SourcedLimits LinearJets LatticeDag.RingSplit.FreeModel

open Recon.Quarter

open FrameRotation


open SectorTests


theorem restore_inputs : ReturnClaim := by
  intro P op D X n o choice g r m q c a h
  have l := common_lattice g r m c a h.toCommonInputs
  refine ⟨h.filledCells,h.manyFields,h.reflectionPositive,h.derivatives,h.wordRotation,
    h.latticeRotations,h.fluxFormula,?_,h.fixedFrame,h.runningWitness,h.expansionBound,
    h.wardBeside,h.stressWard,h.rSquareHalf,h.halfMultiplet,h.latticeCharge,
    h.twistedPair,h.periodicEstimate,h.periodicDerivative,h.nullInP,h.sameExpansion⟩
  intro G t th
  have f := common_facts choice g l q h.toCommonInputs th.toWords
  have k : LatticeFacts (withLimit P t) ⟨opsOf op,G⟩ :=
    ⟨f.points,f.trans,f.rot,f.der,f.refl,f.bound⟩
  exact sectors k th.chosen (h.measure G th.toWords)

theorem route : RouteClaim := by
  intro P op D X n o choice g r m q c a h
  exact quarter_programme choice g r m q c a (restore_inputs choice g r m q c a h)

#print axioms PointProfiles.restore_inputs
#print axioms PointProfiles.route
end PointProfiles
