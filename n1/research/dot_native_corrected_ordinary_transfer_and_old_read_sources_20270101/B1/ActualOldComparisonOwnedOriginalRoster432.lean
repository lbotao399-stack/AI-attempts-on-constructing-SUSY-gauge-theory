import ActualOldComparisonRawRegionOwnership432

/-! Same original existing whole chronological Duhamel roster
indexed by its exact numbered term. The owned raw occurrence
list is a proof decoration of that SAME term, preserving price,
rawEq and chart read. No dedup by resulting raw word. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{Chart Region:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Read"=>OldPhysicalRead (N:=N)(M:=M)
variable [LinearOrder (Slot N.val)]
variable (z0:Chart)
variable (regions:List (Region×List (ActualOldPricedNumberedWord432 (Slot N.val) Read Chart)))
local notation "Owned"=>actualOldOwnedPricedDuhamelExpansion432 z0 regions.reverse
local notation "Old"=>actualOldDressedCommonChartWords432 (N:=N)(M:=M) z0 (regions.map Prod.snd)

theorem actualOldComparisonOwnedRosterErase432:
    Owned.map (·.value)=actualOldPricedDuhamelExpansion432 z0 (regions.map Prod.snd).reverse:=by
  rw [←List.map_reverse]
  exact actualOldOwnedPricedDuhamelExpansion_erase432 z0 regions.reverse

theorem actualOldComparisonOwnedRosterLength432:Owned.length=Old.count:=by
  have hh:=congrArg List.length (actualOldComparisonOwnedRosterErase432 z0 regions)
  simpa [actualOldDressedCommonChartWords432] using hh

def actualOldComparisonOwnedRosterAt432(i:Fin Old.count):
    ActualOldOwnedPricedWord432 (Slot N.val) Read Chart Region:=
  Owned.get ⟨i.val,(actualOldComparisonOwnedRosterLength432 z0 regions).symm ▸ i.isLt⟩

theorem actualOldComparisonOwnedRosterValue432(i:Fin Old.count):
    (actualOldComparisonOwnedRosterAt432 z0 regions i).value=
      (actualOldPricedDuhamelExpansion432 z0 (regions.map Prod.snd).reverse).get i:=by
  unfold actualOldComparisonOwnedRosterAt432
  have he:=actualOldComparisonOwnedRosterErase432 z0 regions
  rw [←he,List.get_map]

theorem actualOldComparisonOwnedRosterRaw432(i:Fin Old.count):
    ((actualOldComparisonOwnedRosterAt432 z0 regions i).letters.map Prod.snd)=Old.raw i:=by
  rw [(actualOldComparisonOwnedRosterAt432 z0 regions i).erase,
    actualOldComparisonOwnedRosterValue432]
  rfl

theorem actualOldComparisonOwnedRosterRead432(i:Fin Old.count)(z:Chart):
    (actualOldComparisonOwnedRosterAt432 z0 regions i).value.word z=Old.word i z:=by
  rw [actualOldComparisonOwnedRosterValue432]
  rfl

theorem actualOldComparisonOwnedRosterPrice432(i:Fin Old.count):
    (actualOldComparisonOwnedRosterAt432 z0 regions i).value.price=Old.price i:=by
  rw [actualOldComparisonOwnedRosterValue432]
  rfl

end
end Step17Source.Occupied.Marked
