import ActualOldNativeGlobalOwnerHull432
import ActualOldOccupiedGasBankCore432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap NativeSchwartz ActualGeneratedSeedGeometry851
noncomputable section
set_option maxHeartbeats 200000
variable {m:ℕ}[NeZero m]{Seed:Type}[Fintype Seed]
local instance b7SelectedBankMetric : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable (sites:Seed→Finset (NativeSite m))(r:ℝ)
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance b7SelectedBankOwnerDecEq:DecidableEq Owner:=Classical.decEq _
variable {E K0 Optional:Type}[Fintype E][DecidableEq E][DecidableEq K0][DecidableEq Optional]
variable (mult:E→ℕ)(Kset:Finset K0)(O:Finset Optional)
local notation "Bset"=>actualOldNativeGlobalFullOwnerRoster432 sites r
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank
def actualOldNativeGlobalFullOwnerKey432(o:Owner):Key:=by
  classical
  exact ⟨.inl o,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨o,actualOldNativeGlobalFullOwnerRosterMem432 sites r o,rfl⟩)⟩
theorem actualOldNativeGlobalFullOwnerKeyVal432(o:Owner):
    (actualOldNativeGlobalFullOwnerKey432 sites r mult Kset O o).val=.inl o:=rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGlobalFullOwnerKeyVal432
