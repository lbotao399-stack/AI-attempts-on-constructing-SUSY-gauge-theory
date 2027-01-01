import ActualOldSelectedHybridDuhamelRegion432
import ActualOldLaterHeldReadToken432

/-! Actual later same-X comparison between the genuine successive
X→Vstar hybrids. The nonidentity P−I/2 sign-part is the SAME
cumulative band bank used by current P0/P1. The actual earlier
stationary C=(1−P)G P is evaluated on EACH successive hybrid in
its native prior coordinate chart. No repeated extensive graph
normalizer or old bare microscopic sign source. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
open Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}{q:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩

/-- Exact nonidentity half sign of actual cumulative projection. -/
def actualOldCumulativeSignPart432
    (hs:List ActualSmoothOccupiedStep)(V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (η K:ℝ)(r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  let A:=actualSmoothHistoryBandColorTransportBank hs V cut r stride a
  let E:=actualSmoothHistoryBandColorErrorBank hs V cut η K r stride a
  (A.mul (ActualCountableColorPath.series actualBandBinomialCoefficient
    (ActualCountableColorPath.pow E))).scale (1/2:ℂ)

def actualOldCumulativeSignPath432
    (hs:List ActualSmoothOccupiedStep)(V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (η K:ℝ)(r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(i j:SpinSite N):
    (actualOldCumulativeSignPart432 hs V cut η K r stride a).Path i j→
    (actualSmoothHistoryBandColorProjectionBank hs V cut η K r stride a).Path i j:=
  Sum.inr

theorem actualOldCumulativeSignCoeff432
    (hs:List ActualSmoothOccupiedStep)(V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (η K:ℝ)(r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(i j:SpinSite N)
    (p:(actualOldCumulativeSignPart432 hs V cut η K r stride a).Path i j):
    (actualOldCumulativeSignPart432 hs V cut η K r stride a).coeff i j p=
    (actualSmoothHistoryBandColorProjectionBank hs V cut η K r stride a).coeff i j
      (actualOldCumulativeSignPath432 hs V cut η K r stride a i j p):=rfl

theorem actualOldCumulativeSignReads432
    (hs:List ActualSmoothOccupiedStep)(V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (η K:ℝ)(r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(i j:SpinSite N)
    (p:(actualOldCumulativeSignPart432 hs V cut η K r stride a).Path i j):
    (actualOldCumulativeSignPart432 hs V cut η K r stride a).reads i j p=
    (actualSmoothHistoryBandColorProjectionBank hs V cut η K r stride a).reads i j
      (actualOldCumulativeSignPath432 hs V cut η K r stride a i j p):=rfl

theorem actualOldCumulativeSignWeight432
    (hs:List ActualSmoothOccupiedStep)(V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (η K:ℝ)(r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(i j:SpinSite N)
    (p:(actualOldCumulativeSignPart432 hs V cut η K r stride a).Path i j):
    (actualOldCumulativeSignPart432 hs V cut η K r stride a).weight i j p=
    (actualSmoothHistoryBandColorProjectionBank hs V cut η K r stride a).weight i j
      (actualOldCumulativeSignPath432 hs V cut η K r stride a i j p):=rfl

/-- Literal same centered fields X,Vstar and original complete
region query; both newest and older use the same actual
cumulative nonidentity sign coefficient labels. -/
def actualOldCumulativeHybridSignBank432
    (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
    (cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(stage:ℕ)
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(η K a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  actualOldCumulativeSignPart432 hs (actualHybridMidField432 X Vstar regionOf stage)
    (actualCenteredFineCut N s.L cutF) η K
    (actualOldHybridSignReadMap432 rX rVs query regionOf stage) 1 a

/-- The actual D(P−1/2) selected finite path bank for a successive
region. Same physical old centered slot map as the current W. -/
def actualOldCumulativeHybridSignNewest432
    (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
    (cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(j:Fin q)
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(η K a:ℝ)
    (keep:∀i l,Finset ((actualOldCumulativeHybridSignBank432 hs s cutF X Vstar regionOf (j.val+1)
      rX rVs query η K a).Path i l)):ActualOldResolvedPath432 (Slot N.val) (Slot N.val) Read:=
  actualOldResolvedColorPath432
    (actualOldCumulativeHybridSignBank432 hs s cutF X Vstar regionOf (j.val+1) rX rVs query η K a)
    keep (actualOldCenteredFineSlotEquiv432 N s.L cutF) (actualOldCenteredFineSlotEquiv432 N s.L cutF)

def actualOldCumulativeHybridSignOlder432
    (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
    (cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(j:Fin q)
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(η K a:ℝ)
    (keep:∀i l,Finset ((actualOldCumulativeHybridSignBank432 hs s cutF X Vstar regionOf (j.val+1)
      rX rVs query η K a).Path i l)):ActualOldResolvedPath432 (Slot N.val) (Slot N.val) Read:=
  actualOldResolvedColorChartPath432
    (actualOldCumulativeHybridSignBank432 hs s cutF X Vstar regionOf (j.val+1) rX rVs query η K a)
    (actualOldCumulativeHybridSignBank432 hs s cutF X Vstar regionOf j.val rX rVs query η K a)
    (fun _ _=>Equiv.refl _) keep
    (actualOldCenteredFineSlotEquiv432 N s.L cutF) (actualOldCenteredFineSlotEquiv432 N s.L cutF)

def actualOldCumulativeHybridBareRotationRegion432
    (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
    (cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(j:Fin q)
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(η K a:ℝ)
    (keep:∀i l,Finset ((actualOldCumulativeHybridSignBank432 hs s cutF X Vstar regionOf (j.val+1)
      rX rVs query η K a).Path i l))
    (terms:List (List (ActualOldSameBareDuhamelPath432
      (actualOldCumulativeHybridSignNewest432 hs s cutF X Vstar regionOf j
        rX rVs query η K a keep).bank)))
    (guard:List Read):ActualOldSelectedDuhamelRegion432 (Slot N.val) Read:=
  let A:=actualOldCumulativeHybridSignNewest432 hs s cutF X Vstar regionOf j rX rVs query η K a keep
  let B:=actualOldCumulativeHybridSignOlder432 hs s cutF X Vstar regionOf j rX rVs query η K a keep
  ⟨A.bank,B.bank,A.reads,B.reads,fun _ _=>Equiv.refl _,terms,guard⟩

/-- dΓ C of the ACTUAL previous stationary state evaluated
on each hybrid. Gin is the same frozen previously measured
stationary family, with its earlier centered chart respected. -/
def actualOldCumulativeHybridGraphBank432
    (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
    (cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(stage:ℕ)
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(η K a:ℝ)
    (Gin:ActualOrdinaryStationaryData N):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  let V:=actualHybridMidField432 X Vstar regionOf stage
  let r:=actualOldHybridSignReadMap432 rX rVs query regionOf stage
  let cut:=actualCenteredFineCut N s.L cutF
  let G:=Gin.incomingBank s V cut r a
  actualColorStationaryC G (actualSmoothHistoryBandColorProjectionBank hs V cut η K r 1 a)

def actualOldCumulativeHybridGraphNewest432
    (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
    (cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(j:Fin q)
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(η K a:ℝ)(Gin:ActualOrdinaryStationaryData N)
    (keep:∀i l,Finset ((actualOldCumulativeHybridGraphBank432 hs s cutF X Vstar regionOf (j.val+1)
      rX rVs query η K a Gin).Path i l)):ActualOldResolvedPath432 (Slot N.val) (Slot N.val) Read:=
  actualOldResolvedColorPath432
    (actualOldCumulativeHybridGraphBank432 hs s cutF X Vstar regionOf (j.val+1) rX rVs query η K a Gin)
    keep (actualOldCenteredFineSlotEquiv432 N s.L cutF) (actualOldCenteredFineSlotEquiv432 N s.L cutF)

def actualOldCumulativeHybridGraphOlder432
    (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
    (cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(j:Fin q)
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(η K a:ℝ)(Gin:ActualOrdinaryStationaryData N)
    (keep:∀i l,Finset ((actualOldCumulativeHybridGraphBank432 hs s cutF X Vstar regionOf (j.val+1)
      rX rVs query η K a Gin).Path i l)):ActualOldResolvedPath432 (Slot N.val) (Slot N.val) Read:=
  actualOldResolvedColorChartPath432
    (actualOldCumulativeHybridGraphBank432 hs s cutF X Vstar regionOf (j.val+1) rX rVs query η K a Gin)
    (actualOldCumulativeHybridGraphBank432 hs s cutF X Vstar regionOf j.val rX rVs query η K a Gin)
    (fun _ _=>Equiv.refl _) keep
    (actualOldCenteredFineSlotEquiv432 N s.L cutF) (actualOldCenteredFineSlotEquiv432 N s.L cutF)

end
end Step17Source.Occupied.Marked
