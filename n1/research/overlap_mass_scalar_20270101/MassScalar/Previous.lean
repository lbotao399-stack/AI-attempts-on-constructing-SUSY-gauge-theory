import ChargedWave.Inputs
import MassScalar.Inputs

/-! Project ChargedWave inputs to the reduced multiplet, without changing a theory. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open GoT LatticeGap LatticeDag.FieldNodes LatticeDag.NameList LatticeDag.Construct LatticeOpen ChargedWave
namespace MassScalar

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem from_wave (h : WaveData P op D X n o) : ReducedData P op D X n o where
  manyFields := h.manyFields
  reflectionPositive := h.reflectionPositive
  derivatives := h.derivatives
  wordRotation := h.wordRotation
  latticeRotations := h.latticeRotations
  fluxFormula := h.fluxFormula
  sectorFreeLimit := h.sectorFreeLimit
  shortDistanceFrame := h.shortDistanceFrame
  charged := h.charged
  expansionBound := h.expansionBound
  wardBeside := h.wardBeside
  stressWard := h.stressWard
  localMultiplet := fun G t a => restrict (h.halfMultiplet G t a)
  latticeCharge := h.latticeCharge
  signal := h.signal
  periodicEstimate := h.periodicEstimate
  nullOnP := h.nullOnP
  sameExpansion := h.sameExpansion

theorem open_of_wave (h : WaveOpen P op D X n o) : ReducedOpen P op D X n o :=
  ⟨from_wave h.toWaveData, h.massComparison, h.contact⟩

theorem zero_of_wave (h : WaveZero P op D X n o) : ReducedZero P op D X n o :=
  ⟨from_wave h.toWaveData, h.contactZero⟩

end MassScalar

#print axioms MassScalar.from_wave
#print axioms MassScalar.open_of_wave
#print axioms MassScalar.zero_of_wave
