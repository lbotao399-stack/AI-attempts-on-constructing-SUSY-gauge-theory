import FstProof
import FstData
import MfiEnd

/-!
# Comparison with the all-weight programme
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

open GoT GoT.Theory LatticeDag.Sectors LatticeDag.Split LatticeDag.Construct
open LatticeDag.BoundsSplit ReconstructedSectors LatticeGap.Xi LatticeDag.NameList LatticeOpen

open LatticeDag.FieldNodes SourcedLimits LinearJets LatticeDag.RingSplit.FreeModel

variable {P : Programme} {op : Selection P.R → LatticeDag.Construct.Moves}
    {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem to_jets (h : FixedInputs P op D X n o) : JetInputs P op D X n o :=
  ⟨h.filledCells,h.manyFields,h.reflectionPositive,h.derivatives,
    h.wordRotation,h.rotationsOnLabels,h.fluxFormula,
    h.sectorFreeLimit,fun G t w => (frame _).mp (h.fixedFrame G t w),h.runningWitness,h.expansionBound,
    h.wardBeside,h.stressWard,h.currentSpinHalf,h.rSquareHalf,
    h.halfMultiplet,h.latticeCharge,h.twistedPair,
    h.periodicEstimate,h.periodicDerivative,h.nullInP,h.sameExpansion⟩

theorem from_jets (h : JetInputs P op D X n o) : FixedInputs P op D X n o :=
  ⟨h.filledCells,h.manyFields,h.reflectionPositive,h.derivatives,
    h.wordRotation,h.rotationsOnLabels,h.fluxFormula,
    h.sectorFreeLimit,fun G t w => (frame _).mpr (h.shortDistanceFrame G t w),h.runningWitness,h.expansionBound,
    h.wardBeside,h.stressWard,h.currentSpinHalf,h.rSquareHalf,
    h.halfMultiplet,h.latticeCharge,h.twistedPair,
    h.periodicEstimate,h.periodicDerivative,h.nullInP,h.sameExpansion⟩

theorem lists : ListsClaim := by
  intro P op D X n o
  exact ⟨⟨to_jets,from_jets⟩,
    ⟨fun h => ⟨to_jets h.toFixedInputs,h.massComparison,h.contact⟩,
     fun h => ⟨from_jets h.toJetInputs,h.massComparison,h.contact⟩⟩,
    ⟨fun h => ⟨to_jets h.toFixedInputs,h.contactZero⟩,
     fun h => ⟨from_jets h.toJetInputs,h.contactZero⟩⟩⟩

theorem programme : FixedTrimClaim := by
  intro P op D X n o v g r l c m h
  exact LinearJets.trim v g r l c m (to_jets h)

#print axioms FrameRotation.to_jets
#print axioms FrameRotation.from_jets
#print axioms FrameRotation.lists
#print axioms FrameRotation.programme
end FrameRotation
