import ActualOldNativeSelectedPacketIntegratedFactorProduct432
import ActualOldNativeOriginalOccupiedAllUsedCovNoCross432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 NativeSchwartz
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
  XuGap.ActualRepairReferenceCell851
open Matrix MeasureTheory
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
variable {n m:ℕ}[NeZero n][NeZero m]{I R Seed:Type}
  [Fintype I][DecidableEq I][Fintype R][Fintype Seed]
local instance b7IntegratedMetric:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable (sites:Seed→Finset (NativeSite m))(r:ℝ)
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance b7IntegratedOwnerDecEq:DecidableEq Owner:=Classical.decEq _
variable {E K0 Optional:Type}[Fintype E][DecidableEq E][DecidableEq K0][DecidableEq Optional]
variable (mult:E→ℕ)(Kset:Finset K0)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult (actualOldNativeGlobalFullOwnerRoster432 sites r) Kset O
variable {FineCell CoarseCell:Type}
def actualOldNativeOriginalOccupiedIntegratedFactorProduct432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (L:ℕ)(F:ActualAuxiliaryForestPaths n)
    (CF:CellComplex (n:=n) (Cell:=FineCell))(CC:CellComplex (n:=m) (Cell:=CoarseCell))
    (P:ActualSelectedGasKey Bank→ActualOldCurrentReadPacket432 n m I)
    (tokens:ActualSelectedGasKey Bank→List (ActualOldPhysicalRead432 n m))
    (base:ActualSelectedGasKey Bank→ActualOrdinaryDecoratedRead n m)
    (hCov:(w.cov A).PosDef)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re):=
  let Q:=fun k:ActualSelectedGasKey Bank=>actualOldNativeCurrentPacketComplete432 L F CF CC (tokens k) (P k)
  let read0:=fun k:ActualSelectedGasKey Bank=>actualOldNativeCurrentPacketCompleteDecorate432 w L F CF CC (tokens k) (P k) (base k)
  let D:=actualOldNativeGlobalFullOwnerRead432 sites r mult Kset O read0
  letI : DecidableEq (actualOrdinaryProjectedComponents D L).ConnectedComponent := Classical.decEq _
  fun (f:∀k:ActualSelectedGasKey Bank,(actualOldComponentCoordinates432 w (Q k).raw (Q k).z→ℝ)→ℂ)=>
    actualOldNativeSelectedPacketIntegratedFactorProduct432 w Q L D
      (fun k i hi q hq=>
        actualOldNativeGlobalFullOwnerReadSubset432 sites r mult Kset O L read0 k
          (actualOldNativeCurrentPacketCompleteUsedAnchor432 w L F CF CC (tokens k) (P k) (base k) i hi q hq))
      A hCov f y hy β hβ
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalOccupiedIntegratedFactorProduct432
