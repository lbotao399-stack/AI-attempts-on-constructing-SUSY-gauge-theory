import ActualOldNativeSelectedGammaCovZero432
import ActualOldNativeOwnerSelectedBank432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 NativeSchwartz
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
  XuGap.ActualRepairReferenceCell851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
variable {n m:ℕ}[NeZero n][NeZero m]{I R Seed:Type}
  [Fintype I][DecidableEq I][Fintype R][Fintype Seed]
local instance b7ActualGammaMetric : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable (sites:Seed→Finset (NativeSite m))(r:ℝ)
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance b7ActualGammaOwnerDecEq:DecidableEq Owner:=Classical.decEq _
variable {E K0 Optional:Type}[Fintype E][DecidableEq E][DecidableEq K0][DecidableEq Optional]
variable (mult:E→ℕ)(Kset:Finset K0)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult (actualOldNativeGlobalFullOwnerRoster432 sites r) Kset O
variable {FineCell CoarseCell:Type}
def actualOldNativeOriginalOccupiedGammaCovZero432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (L:ℕ)(F:ActualAuxiliaryForestPaths n)
    (CF:CellComplex (n:=n) (Cell:=FineCell))(CC:CellComplex (n:=m) (Cell:=CoarseCell))
    (P:ActualSelectedGasKey Bank→ActualOldCurrentReadPacket432 n m I)
    (tokens:ActualSelectedGasKey Bank→List (ActualOldPhysicalRead432 n m))
    (base:ActualSelectedGasKey Bank→ActualOrdinaryDecoratedRead n m)
    (a b:ActualSelectedGasKey Bank):=
  actualOldNativeSelectedGammaCovZero432
    (Seed:=Owner) (Rest:=K0⊕(Optional⊕ActualIncomingRegularCopy mult))
    (actualGasSelectedBank Bank) (actualOldNativeGlobalFullOwnerHull432 sites r)
    w A L F CF CC P tokens base a b
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalOccupiedGammaCovZero432
