import LfiTargets
import SfrEnd

/-!
# Removing the field-equation disjunction keeps all other inputs unchanged
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

open GoT GoT.Theory LatticeDag.Sectors LatticeDag.Split LatticeDag.Construct
open LatticeDag.BoundsSplit ReconstructedSectors LatticeGap.Xi LatticeDag.NameList LatticeOpen

variable {P : Programme} {op : Selection P.R → LatticeDag.Construct.Moves}
    {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}


theorem forget_rank (h : SectorInputs P op D X n o) : JetInputs P op D X n o :=
  ⟨h.filledCells,h.manyFields,h.reflectionPositive,h.derivatives,
    h.wordRotation,h.rotationsOnLabels,h.fluxFormula,
    h.sectorFreeLimit,h.shortDistanceFrame,h.runningWitness,h.expansionBound,
    h.wardBeside,h.stressWard,h.currentSpinHalf,h.rSquareHalf,
    h.halfMultiplet,h.latticeCharge,h.twistedPair,
    h.periodicEstimate,h.periodicDerivative,h.nullInP,h.sameExpansion⟩

theorem restore_rank (a : FreeReadings) (h : JetInputs P op D X n o) : SectorInputs P op D X n o :=
  ⟨h.filledCells,h.manyFields,h.reflectionPositive,h.derivatives,
    Or.inr a,h.wordRotation,h.rotationsOnLabels,h.fluxFormula,
    h.sectorFreeLimit,h.shortDistanceFrame,h.runningWitness,h.expansionBound,
    h.wardBeside,h.stressWard,h.currentSpinHalf,h.rSquareHalf,
    h.halfMultiplet,h.latticeCharge,h.twistedPair,
    h.periodicEstimate,h.periodicDerivative,h.nullInP,h.sameExpansion⟩

theorem data_of_readings (a : FreeReadings) : DataClaim := by
  intro P op D X n o
  exact ⟨⟨restore_rank a,forget_rank⟩,
    ⟨fun h => ⟨restore_rank a h.toJetInputs,h.massComparison,h.contact⟩,
     fun h => ⟨forget_rank h.toSectorInputs,h.massComparison,h.contact⟩⟩,
    ⟨fun h => ⟨restore_rank a h.toJetInputs,h.contactZero⟩,
     fun h => ⟨forget_rank h.toSectorInputs,h.contactZero⟩⟩⟩

#print axioms LinearJets.forget_rank
#print axioms LinearJets.restore_rank
#print axioms LinearJets.data_of_readings
end LinearJets
