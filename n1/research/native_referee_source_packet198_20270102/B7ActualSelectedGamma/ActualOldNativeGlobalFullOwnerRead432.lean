import ActualOldNativeSelectedBankReadInsert432
import ActualOldNativeOwnerSelectedBank432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap NativeSchwartz ActualGeneratedSeedGeometry851 ActualOrdinaryProjectedComponentWindow851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
variable {n m:ℕ}[NeZero n][NeZero m]{Seed:Type}[Fintype Seed]
local instance b7ActualOwnerReadMetric : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable (sites:Seed→Finset (NativeSite m))(r:ℝ)
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance b7ActualOwnerReadDecEq:DecidableEq Owner:=Classical.decEq _
variable {E K0 Optional:Type}[Fintype E][DecidableEq E][DecidableEq K0][DecidableEq Optional]
variable (mult:E→ℕ)(Kset:Finset K0)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult (actualOldNativeGlobalFullOwnerRoster432 sites r) Kset O
def actualOldNativeGlobalFullOwnerRead432
    (read0:ActualSelectedGasKey Bank→ActualOrdinaryDecoratedRead n m)
    (i:ActualSelectedGasKey Bank):ActualOrdinaryDecoratedRead n m:=
  actualOldNativeOwnerOutputInsert432
    (Other:=K0⊕(Optional⊕ActualIncomingRegularCopy mult))
    (actualOldNativeGlobalFullOwnerHull432 sites r) (read0 i) i.val

theorem actualOldNativeGlobalFullOwnerReadHalo432
    (L:ℕ)(read0:ActualSelectedGasKey Bank→ActualOrdinaryDecoratedRead n m)(s:Seed):
    originalFullSeedHalo851 sites r s⊆
      ordinaryOutputCompleteSupport L
        (actualOldNativeGlobalFullOwnerRead432 sites r mult Kset O read0
          (actualOldNativeGlobalFullOwnerKey432 sites r mult Kset O (originalFullSeedOwner851 sites r s))):=by
  unfold actualOldNativeGlobalFullOwnerRead432
  rw [actualOldNativeGlobalFullOwnerKeyVal432]
  rw [actualOldNativeOwnerOutputInsertLeft432]
  exact (actualOldNativeGlobalOwnerHaloSubset432 sites r s).trans Finset.subset_union_right
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGlobalFullOwnerReadHalo432
