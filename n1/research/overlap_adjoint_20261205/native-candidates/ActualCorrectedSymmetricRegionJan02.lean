import ActualOldHistorySymmetricCumulativeHybridComparison432
import ActualOldDressedCommonChartWordRoster432
import ActualOriginalMeasuredSymmetricGraphJan02

/-! Literal corrected Fsigma to Vstar regional path and numbered dressed word,
using the actual final signed/Hermitian/reality band. Finite selected label
and price receipt remain necessary. Native replay pending. -/
noncomputable section
namespace Step17Source.Occupied.OriginalCorrectedSymmetricRegionJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.OriginalMeasuredVariableGraphJan02
open Step17Source.Occupied.OriginalMeasuredSymmetricGraphJan02
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualFiniteSU2OverlapU01
open Matrix
variable {N M:ℕ+}{Read Key I Chart:Type}{q:ℕ}
  [Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "FS" => XuGap.ActualFiniteSU2OverlapU01.Slot N.val
variable [LinearOrder FS]
variable (T:ActualOldMeasuredStationaryState N M Read Key I)
local notation "C" => T.template.common
variable (Fσ Vstar:Chart→Paper.GaugeField N)
variable (regionOf:ActualMidStoredLink432 N→Option (Fin q))
variable (readF readVs query:(Paper.Lattice N×Fin 4)→List Read)
variable (j:Fin q)
local notation "SIGN" z stage =>
  actualOldHistorySymLiteralCumulativeHybridSignBank432 C.spinHs C.spinStep C.cutF
    (Fσ z) (Vstar z) regionOf stage readF readVs query C.η C.K C.a
local notation "GRAPH" z stage =>
  actualOldHistorySymLiteralCumulativeHybridGraphBank432 C.spinHs C.spinStep C.cutF
    (Fσ z) (Vstar z) regionOf stage readF readVs query C.η C.K C.a (measuredToHistory C.Gin)
variable (keepS:∀z i l,Finset ((SIGN z (j.val+1)).Path i l))
variable (terms:∀z,List (List (ActualOldSameBareDuhamelPath432
  (actualOldHistorySymLiteralCumulativeHybridSignNewest432 C.spinHs C.spinStep C.cutF
    (Fσ z) (Vstar z) regionOf j readF readVs query C.η C.K C.a (keepS z)).bank)))
variable (guard:List Read)
local notation "R" z =>
  actualOldHistorySymLiteralCumulativeHybridBareRotationRegion432 C.spinHs C.spinStep C.cutF
    (Fσ z) (Vstar z) regionOf j readF readVs query C.η C.K C.a (keepS z) (terms z) guard
variable (keepG:∀z i l,Finset ((GRAPH z (j.val+1)).Path i l))
local notation "A1" z=>actualOldHistorySymLiteralCumulativeHybridGraphNewest432
  C.spinHs C.spinStep C.cutF (Fσ z) (Vstar z) regionOf j readF readVs query
    C.η C.K C.a (measuredToHistory C.Gin) (keepG z)
local notation "A0" z=>actualOldHistorySymLiteralCumulativeHybridGraphOlder432
  C.spinHs C.spinStep C.cutF (Fσ z) (Vstar z) regionOf j readF readVs query
    C.η C.K C.a (measuredToHistory C.Gin) (keepG z)
structure ActualCorrectedSymmetricChoiceJan02 where
  p:∀z,ActualOldDressedRegionChoice432 (R z) (liftSpin spinJ) (A1 z).bank
  raw:List (SignedSlot FS)
  price:ℝ
  hRaw:∀z,(actualOldDressedRegionWord432 (shape z) (A1 z).reads (A0 z).reads
    (R z) (liftSpin spinJ) (p z)).term.2=raw
  hPrice:∀z,‖(actualOldDressedRegionWord432 (shape z) (A1 z).reads (A0 z).reads
    (R z) (liftSpin spinJ) (p z)).term.1‖≤price

/-- Each value is generated from actual original sign and old graph.
Finite selection remains an input, not arbitrary numerical word callbacks. -/
def actualCorrectedPricedRegionWord
    (d:ActualCorrectedSymmetricChoiceJan02 T Fσ Vstar regionOf readF readVs query j
      keepS terms guard keepG) : ActualOldPricedNumberedWord432 FS Read Chart :=
  actualOldPricedDressedRegionWord432 (fun z=>(A1 z).bank) (fun z=>(A0 z).bank)
    shape (fun z=>(A1 z).reads) (fun z=>(A0 z).reads)
    (fun z=>R z) (liftSpin spinJ) d.p d.raw d.price d.hRaw d.hPrice

section ActualRegionRoster
variable (k:Fin q)
structure ActualCorrectedSymmetricRegionSelectionsJan02 where
  sKeep : ∀z i l,Finset ((SIGN z (k.val+1)).Path i l)
  terms : ∀z,List (List (ActualOldSameBareDuhamelPath432
    (actualOldHistorySymLiteralCumulativeHybridSignNewest432 C.spinHs C.spinStep C.cutF
      (Fσ z) (Vstar z) regionOf k readF readVs query C.η C.K C.a (sKeep z)).bank))
  guard:List Read
  gKeep : ∀z i l,Finset ((GRAPH z (k.val+1)).Path i l)
  choices:List (ActualCorrectedSymmetricChoiceJan02 T Fσ Vstar regionOf readF readVs query k
    sKeep terms guard gKeep)

def actualCorrectedSymmetricSelectedRegionWords
    (d:ActualCorrectedSymmetricRegionSelectionsJan02 T Fσ Vstar regionOf readF readVs query k):
    List (ActualOldPricedNumberedWord432 FS Read Chart) :=
  d.choices.map (actualCorrectedPricedRegionWord T Fσ Vstar regionOf readF readVs query k
    d.sKeep d.terms d.guard d.gKeep)

end ActualRegionRoster
end Step17Source.Occupied.OriginalCorrectedSymmetricRegionJan02
end
