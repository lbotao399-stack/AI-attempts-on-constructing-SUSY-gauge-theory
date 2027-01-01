import SparseRunning.Inputs
import ChargedWave.Inputs

/-! Pass from SparseRunning to the charged plane on exactly the same theories. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open GoT LatticeGap LatticeDag.FieldNodes LatticeDag.NameList LatticeDag.Construct LatticeOpen SparseRunning
namespace ChargedWave

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem from_sparse (h : ProbeData P op D X n o) : WaveData P op D X n o where
  manyFields := h.manyFields
  reflectionPositive := h.reflectionPositive
  derivatives := h.derivatives
  wordRotation := h.wordRotation
  latticeRotations := h.latticeRotations
  fluxFormula := h.fluxFormula
  sectorFreeLimit := h.sectorFreeLimit
  shortDistanceFrame := h.shortDistanceFrame
  charged := fun G t a => from_pair (h.onePair G t a)
  expansionBound := h.expansionBound
  wardBeside := h.wardBeside
  stressWard := h.stressWard
  halfMultiplet := h.halfMultiplet
  latticeCharge := h.latticeCharge
  signal := h.signal
  periodicEstimate := h.periodicEstimate
  nullOnP := h.nullOnP
  sameExpansion := h.sameExpansion

theorem open_of_sparse (h : ProbeOpen P op D X n o) : WaveOpen P op D X n o :=
  ⟨from_sparse h.toProbeData, h.massComparison, h.contact⟩

theorem zero_of_sparse (h : ProbeZero P op D X n o) : WaveZero P op D X n o :=
  ⟨from_sparse h.toProbeData, h.contactZero⟩

end ChargedWave

#print axioms ChargedWave.from_sparse
#print axioms ChargedWave.open_of_sparse
#print axioms ChargedWave.zero_of_sparse
