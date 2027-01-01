import TraceSpin.Inputs
import AxialCurrent.Restore
import AxialCurrent.Inputs

/-! Restrict the previous three equations to two. The old axial equation and existing name bounds give the required current level. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open GoT LatticeGap LatticeDag.FieldNodes LatticeDag.NameList LatticeDag.Construct LatticeOpen TraceSpin
namespace AxialCurrent

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem from_triple (d : LatticeDag.Action.NameDims n) (h : TripleData P op D X n o) : DottedData P op D X n o where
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
  twoMultiplet := fun G t a l => AxialCurrent.forget l a.chosen a.named d (h.threeMultiplet G t a)
  latticeCharge := h.latticeCharge
  signal := h.signal
  periodicEstimate := h.periodicEstimate
  nullOnP := h.nullOnP
  sameExpansion := h.sameExpansion

theorem open_of_triple (d : LatticeDag.Action.NameDims n) (h : TripleOpen P op D X n o) : DottedOpen P op D X n o :=
  ⟨from_triple d h.toTripleData, h.massComparison, h.contact⟩

theorem zero_of_triple (d : LatticeDag.Action.NameDims n) (h : TripleZero P op D X n o) : DottedZero P op D X n o :=
  ⟨from_triple d h.toTripleData, h.contactZero⟩

end AxialCurrent

#print axioms AxialCurrent.from_triple
#print axioms AxialCurrent.open_of_triple
#print axioms AxialCurrent.zero_of_triple
