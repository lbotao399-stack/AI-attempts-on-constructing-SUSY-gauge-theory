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

/-- The actual original recursion on one chosen word in each
retained region has exactly one term, including the no-region
case. No numerical word equality or zero filtering. -/
theorem actualExplicitOriginalSingletonRowsJan02(z0:Chart)(ws:List PWord):
    (actualOldPricedDuhamelExpansion432 z0 (ws.map (fun w=>[w]))).length=1:=by
  rw [←actualExplicitOriginalRegionRowsJan02]
  exact ActualExplicitStrictRegionalOrdinalsJan02.originalSingletonRowsCount
    (fun t q=>actualOldPricedWordJoin432 t q z0) actualExplicitOrdinalUnitJan02 ws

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
/-- Original selected list index is determined by the complete
regional ordinal list, irrespective of equal numerical words. -/
theorem actualExplicitOriginalOrdinalAtInjectiveJan02:
    Function.Injective (fun j:Fin Lw.count=>(actualExplicitOriginalOrdinalAtJan02 z0 regions j).1):=by
  intro i j hij
  have hh:=ActualExplicitStrictRegionalOrdinalsJan02.ordinalLabelIndexInjective
    (fun t q=>actualOldPricedWordJoin432 t q z0) actualExplicitOrdinalUnitJan02
    (regions.reverse.map Prod.snd)
  have hi:Fin Rows.length:=⟨i.val,(actualExplicitOriginalOrdinalLengthJan02 z0 regions).symm ▸ i.isLt⟩
  have hj:Fin Rows.length:=⟨j.val,(actualExplicitOriginalOrdinalLengthJan02 z0 regions).symm ▸ j.isLt⟩
  exact Fin.ext (congrArg Fin.val (hh (a:=hi)(b:=hj) hij))

theorem actualExplicitOriginalOrdinalAtValidJan02(j:Fin Lw.count):
    List.Forall₂ (fun (i:ℕ) xs=>i<xs.length)
      (actualExplicitOriginalOrdinalAtJan02 z0 regions j).1 (regions.reverse.map Prod.snd):=
  ActualExplicitStrictRegionalOrdinalsJan02.ordinalLabelsValid
    (fun t q=>actualOldPricedWordJoin432 t q z0) actualExplicitOrdinalUnitJan02
    (regions.reverse.map Prod.snd) _ (List.get_mem _ _)

theorem actualExplicitOriginalOrdinalAtCountJan02(j:Fin Lw.count):
    (actualExplicitOriginalOrdinalAtJan02 z0 regions j).1.length=regions.reverse.length:=by
  simpa using (actualExplicitOriginalOrdinalAtValidJan02 z0 regions j).length_eq

/-- Construct the genuine original Lw selected Fin row from
a complete valid ordinal list. The witness is unique by the
actual indexed label injectivity; no outside branch completion
or numerical value search occurs. -/
theorem actualExplicitOriginalOrdinalAtExistsJan02(ords:List ℕ)
    (h:List.Forall₂ (fun (i:ℕ) xs=>i<xs.length) ords (regions.reverse.map Prod.snd)):
    ∃j:Fin Lw.count,(actualExplicitOriginalOrdinalAtJan02 z0 regions j).1=ords:=by
  obtain ⟨i,hi⟩:=ActualExplicitStrictRegionalOrdinalsJan02.ordinalLabelIndexExists
    (fun t q=>actualOldPricedWordJoin432 t q z0) actualExplicitOrdinalUnitJan02
    (regions.reverse.map Prod.snd) ords h
  let j:Fin Lw.count:=Fin.cast (actualExplicitOriginalOrdinalLengthJan02 z0 regions) i
  exact ⟨j,by simpa [actualExplicitOriginalOrdinalAtJan02,j] using hi⟩

end
end Step17Source.Occupied.Marked
