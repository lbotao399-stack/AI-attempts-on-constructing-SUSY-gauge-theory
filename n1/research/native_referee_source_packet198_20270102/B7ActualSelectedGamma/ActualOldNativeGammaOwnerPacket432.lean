import ActualGeneratedPhysicalComponentPacketOwned432
import ActualOldNativeGlobalFullOwnerRead432
import ActualOldNativeOwnerSelectedBank432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap NativeSchwartz ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
  ActualChosenSeedSector851 ActualPhysicalRowPriceBinding851 ActualOutputBadMagnitudeCoverage851
  ActualOrdinaryProjectedComponentWindow851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 200000
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C] {n m:ℕ}[NeZero n][NeZero m]
local instance b7GammaThinMetric : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
variable (L:ℕ)(Sf:Finset F)(Sn:Finset B)(r:ℝ)
local notation "sites"=>generatedSeedSites X L (fun x:NativeSite m=>x) Sf Sn (actualOutputBadSites X)
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance b7GammaThinOwnerDecEq:DecidableEq Owner:=Classical.decEq _
variable {E K0 Optional:Type}[Fintype E][DecidableEq E][DecidableEq K0][DecidableEq Optional]
variable (mult:E→ℕ)(Kset:Finset K0)(O:Finset Optional)
local notation "Bset"=>actualOldNativeGlobalFullOwnerRoster432 sites r
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
def actualOldNativeGammaPacketOwned432
    (read0:ActualSelectedGasKey Bank→ActualOrdinaryDecoratedRead n m)
    (hr:1≤r)(P:Finset C)(u:ActualSelectedGasKey Bank):=
  let read:=actualOldNativeGlobalFullOwnerRead432 sites r mult Kset O read0
  let support:=fun i:ActualSelectedGasKey Bank=>ordinaryOutputCompleteSupport L (read i)
  let key:=actualOldNativeGlobalFullOwnerKey432 sites r mult Kset O
  actualGeneratedPhysicalComponentPacketOwned432 X L Sf Sn r hr P support key
    ((mixedPackingGraph944 support).connectedComponentMk u)
    (actualOldNativeGlobalFullOwnerReadHalo432 sites r mult Kset O L read0)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGammaPacketOwned432
