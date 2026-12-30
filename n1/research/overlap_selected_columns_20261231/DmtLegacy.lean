import DmtDynamics

/-!
# The prior sector scaling hypotheses suffice for the new test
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



theorem shared (h : TurnInputs P op D X n o) : CommonInputs P op D X n o :=
  ⟨h.filledCells,h.manyFields,h.reflectionPositive,h.derivatives,h.wordRotation,
    h.latticeRotations,h.fluxFormula,h.fixedFrame,h.runningWitness,h.expansionBound,
    h.wardBeside,h.stressWard,h.rSquareHalf,h.halfMultiplet,h.latticeCharge,
    h.twistedPair,h.periodicEstimate,h.periodicDerivative,h.nullInP,h.sameExpansion⟩

theorem prior : PriorClaim := by
  intro P op D X n o choice g r m q c a h
  have u := shared h
  have l := common_lattice g r m c a u
  obtain ⟨⟨s⟩,_⟩ := models choice g l q u
  refine ⟨u,fun G t th => ?_⟩
  obtain ⟨k,z,y⟩ := dynamics choice g l q u th
  obtain ⟨⟨C⟩,e⟩ := from_scaling (P := withLimit P t) k th.chosen z y (h.fixedFrame G t th) (h.sectorFreeLimit G t th) s
  exact ⟨s,C,e C⟩

#print axioms SectorTests.shared
#print axioms SectorTests.prior
end SectorTests
