import ActualOldNativeIncomingFactorialOnce432
import ActualOldNativeGlobalFullOwnerRead432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap NativeSchwartz ActualGeneratedSeedGeometry851 ActualOrdinaryProjectedComponentWindow851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
variable {n m:ℕ}[NeZero n][NeZero m]{Seed:Type}[Fintype Seed]
local instance b7FactorialMetric : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable (sites:Seed→Finset (NativeSite m))(r:ℝ)
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance b7FactorialOwnerDecEq:DecidableEq Owner:=Classical.decEq _
variable {E K0 Optional:Type}[Fintype E][DecidableEq E][DecidableEq K0][DecidableEq Optional]
variable (mult:E→ℕ)(Kset:Finset K0)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult (actualOldNativeGlobalFullOwnerRoster432 sites r) Kset O

def actualOldNativeOriginalOccupiedIncomingFactorial432
    (L:ℕ)(read0:ActualSelectedGasKey Bank→ActualOrdinaryDecoratedRead n m)
    (e:E) (anchor:NativeSite m):=
  let D : ActualSelectedGasKey Bank→ActualOrdinaryDecoratedRead n m :=
    actualOldNativeGlobalFullOwnerRead432 sites r mult Kset O read0
  let copy : Fin (mult e)→ActualSelectedGasKey Bank :=
    actualOldNativeIncomingCopyKey432 mult (actualOldNativeGlobalFullOwnerRoster432 sites r) Kset O e
  fun (hAnchor:∀i,anchor∈ordinaryOutputCompleteSupport L (D (copy i))) =>
    actualOldNativeIncomingFactorialOnce432 L D (mult e) copy anchor hAnchor

def actualOldNativeOriginalOccupiedIncomingAllOrZero432
    (L:ℕ)(read0:ActualSelectedGasKey Bank→ActualOrdinaryDecoratedRead n m)
    (e:E) (anchor:NativeSite m):=
  let D : ActualSelectedGasKey Bank→ActualOrdinaryDecoratedRead n m :=
    actualOldNativeGlobalFullOwnerRead432 sites r mult Kset O read0
  let copy : Fin (mult e)→ActualSelectedGasKey Bank :=
    actualOldNativeIncomingCopyKey432 mult (actualOldNativeGlobalFullOwnerRoster432 sites r) Kset O e
  fun (hAnchor:∀i,anchor∈ordinaryOutputCompleteSupport L (D (copy i))) =>
    actualOldNativeIncomingCountAllOrZero432 L D (mult e) copy anchor hAnchor
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalOccupiedIncomingFactorial432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalOccupiedIncomingAllOrZero432
