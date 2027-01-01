import MassScalar.Inputs
import TraceSpin.Restore
import TraceSpin.Inputs

/-! Restrict the previous four equations to the three retained here on the same theory. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open GoT LatticeGap LatticeDag.FieldNodes LatticeDag.NameList LatticeDag.Construct LatticeOpen MassScalar
namespace TraceSpin

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem from_scalar (h : ReducedData P op D X n o) : TripleData P op D X n o where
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
  threeMultiplet := fun G t a => forget (h.localMultiplet G t a)
  latticeCharge := h.latticeCharge
  signal := h.signal
  periodicEstimate := h.periodicEstimate
  nullOnP := h.nullOnP
  sameExpansion := h.sameExpansion

theorem open_of_scalar (h : ReducedOpen P op D X n o) : TripleOpen P op D X n o :=
  ⟨from_scalar h.toReducedData, h.massComparison, h.contact⟩

theorem zero_of_scalar (h : ReducedZero P op D X n o) : TripleZero P op D X n o :=
  ⟨from_scalar h.toReducedData, h.contactZero⟩

end TraceSpin

#print axioms TraceSpin.from_scalar
#print axioms TraceSpin.open_of_scalar
#print axioms TraceSpin.zero_of_scalar
