import SparseRunning.Inputs
import SparseRunning.LogLimit

/-! The old running estimate suffices for the new field for exactly the original Theories. The name table already supplies both representatives. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open GoT LatticeGap LatticeDag.FieldNodes LatticeDag.NameList LatticeDag.Construct LatticeOpen MagneticVacuum
namespace SparseRunning

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem from_previous (h : Remaining P op D X n o) : ProbeData P op D X n o where
  manyFields := h.manyFields
  reflectionPositive := h.reflectionPositive
  derivatives := h.derivatives
  wordRotation := h.wordRotation
  latticeRotations := h.latticeRotations
  fluxFormula := h.fluxFormula
  sectorFreeLimit := h.sectorFreeLimit
  shortDistanceFrame := h.shortDistanceFrame
  onePair := fun G t a => original_pair a.named (h.runningWitness G t a)
  expansionBound := h.expansionBound
  wardBeside := h.wardBeside
  stressWard := h.stressWard
  halfMultiplet := h.halfMultiplet
  latticeCharge := h.latticeCharge
  signal := h.signal
  periodicEstimate := h.periodicEstimate
  nullOnP := h.nullOnP
  sameExpansion := h.sameExpansion

theorem open_of_previous (h : OpenRest P op D X n o) : ProbeOpen P op D X n o :=
  ⟨from_previous h.toRemaining, h.massComparison, h.contact⟩

theorem zero_of_previous (h : ZeroRest P op D X n o) : ProbeZero P op D X n o :=
  ⟨from_previous h.toRemaining, h.contactZero⟩

end SparseRunning

#print axioms SparseRunning.from_previous
#print axioms SparseRunning.open_of_previous
#print axioms SparseRunning.zero_of_previous
