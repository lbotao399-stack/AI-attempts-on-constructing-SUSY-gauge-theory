import ActualOldHistoryLiteralCumulativeHybridComparison432
import ActualOldHistoryPhysicalStationaryBorel432

/-! Actual chronological same-X→Vs hybrid comparison path
Borel, genuine per-stage query/role read maps. RegionOf is
the predeclared structural decision set, not reselected
by numerical z; original chosen branch contains all tests. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
open MeasureTheory
noncomputable section
variable {N:ℕ+}{Read Z:Type}[MeasurableSpace Z]{q:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (cutF:Paper.Lattice N)(X Vs:Z→Paper.GaugeField N)
variable (hX:∀e,Measurable(fun z=>X z e))(hVs:∀e,Measurable(fun z=>Vs z e))
variable (regionOf:ActualMidStoredLink432 N→Option (Fin q))
variable (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(η K a:ℝ)(z0:Z)

theorem actualOldHistoryLiteralHybridFieldMeasurable432(stage:ℕ)(e:ActualMidStoredLink432 N):
    Measurable(fun z=>actualHybridMidField432 (X z) (Vs z) regionOf stage e):=by
  unfold actualHybridMidField432
  cases hr:regionOf e with
  | none=>simpa [hr] using hX e
  | some j=>by_cases hj:j.val<stage
              · simpa [hr,hj] using hVs e
              · simpa [hr,hj] using hX e

local notation "U" stage=>fun z=>actualHybridMidField432 (X z) (Vs z) regionOf stage
local notation "hU" stage=>actualOldHistoryLiteralHybridFieldMeasurable432 X Vs hX hVs regionOf stage
local notation "r" stage=>actualOldHybridSignReadMap432 rX rVs query regionOf stage
local notation "cut"=>actualCenteredFineCut N s.L cutF

def actualOldHistoryLiteralHybridSignBorel432(stage:ℕ):
    ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read:=
  let A:=actualOldHistoryTransportBorel432 (U stage) (hU stage) hs cut (r stage) 1 a z0
  let E:=actualOldHistoryErrorBorel432 (U stage) (hU stage) hs cut (r stage) 1 a η K z0
  (A.mul (ActualOldFixedPathBorel432.series (fun n _=>actualBandBinomialCoefficient n)
    (fun _=>measurable_const) (ActualOldFixedPathBorel432.pow E))).scale (fun _=>1/2) measurable_const

theorem actualOldHistoryLiteralHybridSignBorel_bank432(stage:ℕ)(z:Z):
    (actualOldHistoryLiteralHybridSignBorel432 hs s cutF X Vs hX hVs regionOf rX rVs query
      η K a z0 stage).bank z=
      actualOldHistoryLiteralCumulativeHybridSignBank432 hs s cutF (X z) (Vs z) regionOf stage
        rX rVs query η K a:=by
  simp [actualOldHistoryLiteralHybridSignBorel432,actualOldHistoryLiteralCumulativeHybridSignBank432,
    actualOldHistoryLiteralCumulativeSignPart432,actualOldHistoryTransportBorel432,
    actualOldHistoryErrorBorel432,ActualOldFixedPathBorel432.pow_bank,ActualOldFixedPathBorel432.bank]

variable (Gin:ActualOldHistoryPhysicalStationary432 N)
def actualOldHistoryLiteralHybridGraphBorel432(stage:ℕ):
    ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read:=
  let G:=actualOldHistoryStationaryIncomingBorel432 Gin s (U stage) (hU stage) cut (r stage) a z0
  let P:=actualOldHistoryProjectionBorel432 (U stage) (hU stage) hs cut (r stage) 1 a η K z0
  ActualOldFixedPathBorel432.stationaryC G P

theorem actualOldHistoryLiteralHybridGraphBorel_bank432(stage:ℕ)(z:Z):
    (actualOldHistoryLiteralHybridGraphBorel432 hs s cutF X Vs hX hVs regionOf rX rVs query
      η K a z0 Gin stage).bank z=
      actualOldHistoryLiteralCumulativeHybridGraphBank432 hs s cutF (X z) (Vs z) regionOf stage
        rX rVs query η K a Gin:=by
  simp [actualOldHistoryLiteralHybridGraphBorel432,ActualOldFixedPathBorel432.stationaryC,
    actualOldHistoryLiteralCumulativeHybridGraphBank432,actualColorStationaryC,
    actualOldHistoryStationaryIncomingBorel_bank432,actualOldHistoryProjectionBorelBank432]

/-- The exact old centered slot finite resolver, not the
author slot of a different cut. Fix the actual keep roster. -/
theorem actualOldHistoryResolvedOldCenteredCoeffBorel432
    (A:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read)
    (keep:∀i j,Finset (A.Path i j))(i j:Slot N.val)
    (p:keep ((actualOldCenteredFineSlotEquiv432 N s.L cutF i).1)
      ((actualOldCenteredFineSlotEquiv432 N s.L cutF j).1)):
    Measurable (fun z=>(actualOldResolvedColorPath432 (A.bank z) keep
      (actualOldCenteredFineSlotEquiv432 N s.L cutF) (actualOldCenteredFineSlotEquiv432 N s.L cutF)).bank.coef i j p):=
  A.measurableCoeff (actualOldCenteredFineSlotEquiv432 N s.L cutF i).1
    (actualOldCenteredFineSlotEquiv432 N s.L cutF j).1 p.val
    (actualOldCenteredFineSlotEquiv432 N s.L cutF i).2 (actualOldCenteredFineSlotEquiv432 N s.L cutF j).2

end Step17Source.Occupied.Marked
