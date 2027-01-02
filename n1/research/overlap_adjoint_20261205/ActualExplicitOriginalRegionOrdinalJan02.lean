import B7ActualOldComparisonPickedRegionReadRoster432
import ActualExplicitStrictRegionalOrdinalsJan02

/-! The exact original finite region list carries ordinal choices
through its own reversed flatMap recursion, even when distinct
choices erase to the same word (or yield no letters). -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {F Read Chart Region:Type}[Fintype F][DecidableEq F][LinearOrder F]
local notation "PWord"=>ActualOldPricedNumberedWord432 F Read Chart
def actualExplicitOrdinalUnitJan02 : PWord :=
  ⟨fun _=>⟨(1,[]),[]⟩,[],fun _=>rfl,1,fun _=>by simp⟩

theorem actualExplicitOriginalRegionRowsJan02(z0:Chart)(rs:List(List PWord)):
    ActualExplicitStrictRegionalOrdinalsJan02.originalRows
      (fun t q=>actualOldPricedWordJoin432 t q z0)
      actualExplicitOrdinalUnitJan02 rs=
    actualOldPricedDuhamelExpansion432 z0 rs:=by
  induction rs with
  | nil=>rfl
  | cons xs rs ih=>
    simp only [ActualExplicitStrictRegionalOrdinalsJan02.originalRows,
      actualOldPricedDuhamelExpansion432,ih]

def actualExplicitOriginalOrdinalRowsJan02(z0:Chart)(rs:List(List PWord)) :=
  ActualExplicitStrictRegionalOrdinalsJan02.ordinalRows
    (fun t q=>actualOldPricedWordJoin432 t q z0)
    actualExplicitOrdinalUnitJan02 rs

theorem actualExplicitOriginalOrdinalEraseJan02(z0:Chart)(rs:List(List PWord)):
    (actualExplicitOriginalOrdinalRowsJan02 z0 rs).map Prod.snd=
    actualOldPricedDuhamelExpansion432 z0 rs:=by
  rw [actualExplicitOriginalOrdinalRowsJan02,
    ActualExplicitStrictRegionalOrdinalsJan02.ordinalErase,
    actualExplicitOriginalRegionRowsJan02]

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "ORead"=>OldPhysicalRead (N:=N)(M:=M)
variable [LinearOrder (Slot N.val)][DecidableEq Region]
variable (z0:Chart)
variable (regions:List (Region×List(ActualOldPricedNumberedWord432 (Slot N.val) ORead Chart)))
local notation "Rows"=>actualExplicitOriginalOrdinalRowsJan02 z0 (regions.reverse.map Prod.snd)
local notation "Lw"=>actualOldDressedCommonChartWords432 (N:=N)(M:=M) z0 (regions.map Prod.snd)

theorem actualExplicitOriginalOrdinalLengthJan02:Rows.length=Lw.count:=by
  have h:=congrArg List.length
    (actualExplicitOriginalOrdinalEraseJan02 z0 (regions.reverse.map Prod.snd))
  simpa [actualOldDressedCommonChartWords432,List.map_reverse] using h

def actualExplicitOriginalOrdinalAtJan02(j:Fin Lw.count):=
  Rows.get ⟨j.val,(actualExplicitOriginalOrdinalLengthJan02 z0 regions).symm ▸ j.isLt⟩

theorem actualExplicitOriginalOrdinalAtValueJan02(j:Fin Lw.count)(z:Chart):
    (actualExplicitOriginalOrdinalAtJan02 z0 regions j).2.word z=Lw.word j z:=by
  unfold actualExplicitOriginalOrdinalAtJan02 actualOldDressedCommonChartWords432
  rw [←List.map_reverse,←actualExplicitOriginalOrdinalEraseJan02 z0
    (regions.reverse.map Prod.snd),List.get_map]
end
end Step17Source.Occupied.Marked
