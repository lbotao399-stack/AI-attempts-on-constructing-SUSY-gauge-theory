import ActualOldSelectedHybridDuhamelRegion432
import ActualOldHistoryPhysicalStationary432
import ActualOldHistorySymmetricPhysicalBandLiftIso432

/-! Direct numerical rebind of actual later same-X comparison between the genuine successive
X→Vstar hybrids. The nonidentity P−I/2 sign-part is the SAME
cumulative band bank used by current P0/P1 in ActualOldHistorySymmetricPhysicalBand432. This source removes the previously unresolved actualSmoothHistoryBandColor* names. The actual earlier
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
def actualOldHistorySymLiteralCumulativeSignPart432
    (hs:List ActualSmoothOccupiedStep)(V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (η K:ℝ)(r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  (actualOldHistorySymmetricFullSign432 hs V cut η K r stride a).scale (1/2)

/-- The original half sign has the same fixed path labels
through every successive hybrid. Explicit recursive equivalence
handles all dependent power/series branches. -/
def actualOldHistorySymLiteralCumulativeSignIso432
    (hs:List ActualSmoothOccupiedStep)(U V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (η K a:ℝ)(rU rV:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ):
    ActualOldColorPathLiftIso432
      (actualOldHistorySymLiteralCumulativeSignPart432 hs U cut η K rU stride a)
      (actualOldHistorySymLiteralCumulativeSignPart432 hs V cut η K rV stride a):=
  (actualOldHistorySymmetricFullSignIso432 hs U V cut η K a rU rV stride).scale (1/2) (1/2)

def actualOldHistorySymLiteralCumulativeSignPath432
    (hs:List ActualSmoothOccupiedStep)(V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (η K:ℝ)(r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(i j:SpinSite N):
    (actualOldHistorySymLiteralCumulativeSignPart432 hs V cut η K r stride a).Path i j→
    (actualOldHistorySymmetricProjectionBank432 hs V cut η K r stride a).Path i j:=
  Sum.inr

theorem actualOldHistorySymLiteralCumulativeSignCoeff432
    (hs:List ActualSmoothOccupiedStep)(V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (η K:ℝ)(r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(i j:SpinSite N)
    (p:(actualOldHistorySymLiteralCumulativeSignPart432 hs V cut η K r stride a).Path i j):
    (actualOldHistorySymLiteralCumulativeSignPart432 hs V cut η K r stride a).coeff i j p=
    (actualOldHistorySymmetricProjectionBank432 hs V cut η K r stride a).coeff i j
      (actualOldHistorySymLiteralCumulativeSignPath432 hs V cut η K r stride a i j p):=rfl

theorem actualOldHistorySymLiteralCumulativeSignReads432
    (hs:List ActualSmoothOccupiedStep)(V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (η K:ℝ)(r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(i j:SpinSite N)
    (p:(actualOldHistorySymLiteralCumulativeSignPart432 hs V cut η K r stride a).Path i j):
    (actualOldHistorySymLiteralCumulativeSignPart432 hs V cut η K r stride a).reads i j p=
    (actualOldHistorySymmetricProjectionBank432 hs V cut η K r stride a).reads i j
      (actualOldHistorySymLiteralCumulativeSignPath432 hs V cut η K r stride a i j p):=rfl

theorem actualOldHistorySymLiteralCumulativeSignWeight432
    (hs:List ActualSmoothOccupiedStep)(V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (η K:ℝ)(r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(i j:SpinSite N)
    (p:(actualOldHistorySymLiteralCumulativeSignPart432 hs V cut η K r stride a).Path i j):
    (actualOldHistorySymLiteralCumulativeSignPart432 hs V cut η K r stride a).weight i j p=
    (actualOldHistorySymmetricProjectionBank432 hs V cut η K r stride a).weight i j
      (actualOldHistorySymLiteralCumulativeSignPath432 hs V cut η K r stride a i j p):=rfl

/-- Literal same centered fields X,Vstar and original complete
region query; both newest and older use the same actual
cumulative nonidentity sign coefficient labels. -/
def actualOldHistorySymLiteralCumulativeHybridSignBank432
    (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
    (cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(stage:ℕ)
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(η K a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  actualOldHistorySymLiteralCumulativeSignPart432 hs (actualHybridMidField432 X Vstar regionOf stage)
    (actualCenteredFineCut N s.L cutF) η K
    (actualOldHybridSignReadMap432 rX rVs query regionOf stage) 1 a

/-- The actual D(P−1/2) selected finite path bank for a successive
region. Same physical old centered slot map as the current W. -/
def actualOldHistorySymLiteralCumulativeHybridSignNewest432
    (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
    (cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(j:Fin q)
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(η K a:ℝ)
    (keep:∀i l,Finset ((actualOldHistorySymLiteralCumulativeHybridSignBank432 hs s cutF X Vstar regionOf (j.val+1)
      rX rVs query η K a).Path i l)):ActualOldResolvedPath432 (Slot N.val) (Slot N.val) Read:=
  actualOldResolvedColorPath432
    (actualOldHistorySymLiteralCumulativeHybridSignBank432 hs s cutF X Vstar regionOf (j.val+1) rX rVs query η K a)
    keep (actualOldCenteredFineSlotEquiv432 N s.L cutF) (actualOldCenteredFineSlotEquiv432 N s.L cutF)

def actualOldHistorySymLiteralCumulativeHybridSignOlder432
    (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
    (cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(j:Fin q)
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(η K a:ℝ)
    (keep:∀i l,Finset ((actualOldHistorySymLiteralCumulativeHybridSignBank432 hs s cutF X Vstar regionOf (j.val+1)
      rX rVs query η K a).Path i l)):ActualOldResolvedPath432 (Slot N.val) (Slot N.val) Read:=
  actualOldResolvedColorChartPath432
    (actualOldHistorySymLiteralCumulativeHybridSignBank432 hs s cutF X Vstar regionOf (j.val+1) rX rVs query η K a)
    (actualOldHistorySymLiteralCumulativeHybridSignBank432 hs s cutF X Vstar regionOf j.val rX rVs query η K a)
    (actualOldHistorySymLiteralCumulativeSignIso432 hs
      (actualHybridMidField432 X Vstar regionOf (j.val+1))
      (actualHybridMidField432 X Vstar regionOf j.val)
      (actualCenteredFineCut N s.L cutF) η K a
      (actualOldHybridSignReadMap432 rX rVs query regionOf (j.val+1))
      (actualOldHybridSignReadMap432 rX rVs query regionOf j.val) 1).shape keep
    (actualOldCenteredFineSlotEquiv432 N s.L cutF) (actualOldCenteredFineSlotEquiv432 N s.L cutF)

def actualOldHistorySymLiteralCumulativeHybridBareRotationRegion432
    (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
    (cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(j:Fin q)
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(η K a:ℝ)
    (keep:∀i l,Finset ((actualOldHistorySymLiteralCumulativeHybridSignBank432 hs s cutF X Vstar regionOf (j.val+1)
      rX rVs query η K a).Path i l))
    (terms:List (List (ActualOldSameBareDuhamelPath432
      (actualOldHistorySymLiteralCumulativeHybridSignNewest432 hs s cutF X Vstar regionOf j
        rX rVs query η K a keep).bank)))
    (guard:List Read):ActualOldSelectedDuhamelRegion432 (Slot N.val) Read:=
  let A:=actualOldHistorySymLiteralCumulativeHybridSignNewest432 hs s cutF X Vstar regionOf j rX rVs query η K a keep
  let B:=actualOldHistorySymLiteralCumulativeHybridSignOlder432 hs s cutF X Vstar regionOf j rX rVs query η K a keep
  ⟨A.bank,B.bank,A.reads,B.reads,fun _ _=>Equiv.refl _,terms,guard⟩

/-- dΓ C of the ACTUAL previous stationary state evaluated
on each hybrid. Gin is the same frozen previously measured
stationary family, with its earlier centered chart respected. -/
def actualOldHistorySymLiteralCumulativeHybridGraphBank432
    (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
    (cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(stage:ℕ)
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(η K a:ℝ)
    (Gin:ActualOldHistoryPhysicalStationary432 N):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  let V:=actualHybridMidField432 X Vstar regionOf stage
  let r:=actualOldHybridSignReadMap432 rX rVs query regionOf stage
  let cut:=actualCenteredFineCut N s.L cutF
  let G:=Gin.incomingBank s V cut r a
  actualColorStationaryC G (actualOldHistorySymmetricProjectionBank432 hs V cut η K r 1 a)

def actualOldHistorySymLiteralCumulativeHybridGraphIso432
    (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
    (cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(j:Fin q)
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(η K a:ℝ)(Gin:ActualOldHistoryPhysicalStationary432 N):
    ActualOldColorPathLiftIso432
      (actualOldHistorySymLiteralCumulativeHybridGraphBank432 hs s cutF X Vstar regionOf (j.val+1)
        rX rVs query η K a Gin)
      (actualOldHistorySymLiteralCumulativeHybridGraphBank432 hs s cutF X Vstar regionOf j.val
        rX rVs query η K a Gin):=
  let U:=actualHybridMidField432 X Vstar regionOf (j.val+1)
  let V:=actualHybridMidField432 X Vstar regionOf j.val
  let rU:=actualOldHybridSignReadMap432 rX rVs query regionOf (j.val+1)
  let rV:=actualOldHybridSignReadMap432 rX rVs query regionOf j.val
  let cut:=actualCenteredFineCut N s.L cutF
  let uG:ActualOldColorPathLiftIso432 (Gin.incomingBank s U cut rU a) (Gin.incomingBank s V cut rV a):=
    Gin.incomingLiftIso s U V cut rU rV a
  uG.stationaryC (actualOldHistorySymmetricProjectionIso432 hs U V cut η K a rU rV 1)

def actualOldHistorySymLiteralCumulativeHybridGraphNewest432
    (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
    (cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(j:Fin q)
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(η K a:ℝ)(Gin:ActualOldHistoryPhysicalStationary432 N)
    (keep:∀i l,Finset ((actualOldHistorySymLiteralCumulativeHybridGraphBank432 hs s cutF X Vstar regionOf (j.val+1)
      rX rVs query η K a Gin).Path i l)):ActualOldResolvedPath432 (Slot N.val) (Slot N.val) Read:=
  actualOldResolvedColorPath432
    (actualOldHistorySymLiteralCumulativeHybridGraphBank432 hs s cutF X Vstar regionOf (j.val+1) rX rVs query η K a Gin)
    keep (actualOldCenteredFineSlotEquiv432 N s.L cutF) (actualOldCenteredFineSlotEquiv432 N s.L cutF)

def actualOldHistorySymLiteralCumulativeHybridGraphOlder432
    (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
    (cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(j:Fin q)
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(η K a:ℝ)(Gin:ActualOldHistoryPhysicalStationary432 N)
    (keep:∀i l,Finset ((actualOldHistorySymLiteralCumulativeHybridGraphBank432 hs s cutF X Vstar regionOf (j.val+1)
      rX rVs query η K a Gin).Path i l)):ActualOldResolvedPath432 (Slot N.val) (Slot N.val) Read:=
  actualOldResolvedColorChartPath432
    (actualOldHistorySymLiteralCumulativeHybridGraphBank432 hs s cutF X Vstar regionOf (j.val+1) rX rVs query η K a Gin)
    (actualOldHistorySymLiteralCumulativeHybridGraphBank432 hs s cutF X Vstar regionOf j.val rX rVs query η K a Gin)
    (actualOldHistorySymLiteralCumulativeHybridGraphIso432 hs s cutF X Vstar regionOf j
      rX rVs query η K a Gin).shape keep
    (actualOldCenteredFineSlotEquiv432 N s.L cutF) (actualOldCenteredFineSlotEquiv432 N s.L cutF)

end
end Step17Source.Occupied.Marked
