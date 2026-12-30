import SfrTargets

/-!
# Comparison with the two parent lists of open leaves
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

theorem retain (h : CommonLeaves P op D X n o) : SectorInputs P op D X n o :=
  ⟨h.filledCells,h.manyFields,h.reflectionPositive,h.derivatives,
    Or.inl h.fieldEquations,h.wordRotation,h.rotationsOnLabels,h.fluxFormula,
    h.sectorFreeLimit,h.shortDistanceFrame,h.runningWitness,h.expansionBound,
    h.wardBeside,h.stressWard,h.currentSpinHalf,h.rSquareHalf,
    h.halfMultiplet,h.latticeCharge,h.twistedPair,
    h.periodicEstimate,h.periodicDerivative,h.nullInP,h.sameExpansion⟩

theorem input_comparison : InputClaim := by
  intro P op D X n o
  exact ⟨fun h => ⟨retain h.toCommonLeaves,h.massComparison,h.contact⟩,
    fun h => ⟨retain h.toCommonLeaves,h.contactZero⟩⟩

#print axioms SourcedLimits.retain
#print axioms SourcedLimits.input_comparison
end SourcedLimits
