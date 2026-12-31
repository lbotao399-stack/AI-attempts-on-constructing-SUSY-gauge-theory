import ActualOldDressedCommonChartWordRoster432

/-! Actual Regions §2–3 comparison surviving slot representative:
the first occurrence of that sign at the same coordinate in
the ENTIRE reversed ordered picked word. Keep all raw occurrences
and region ownership including deleted ones. No re-reduction
per region and no new absolute multiplicity. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {F Read Chart Region:Type}[Fintype F][DecidableEq F][LinearOrder F]

structure ActualOldOwnedPricedWord432 (F Read Chart Region:Type) where
  value:ActualOldPricedNumberedWord432 F Read Chart
  letters:List (Region×SignedSlot F)
  erase:(letters.map Prod.snd)=value.raw

def actualOldOwnedPricedWord432 (r:Region)(v:ActualOldPricedNumberedWord432 F Read Chart):
    ActualOldOwnedPricedWord432 F Read Chart Region:=
  ⟨v,v.raw.map (fun a=>(r,a)),by simp [List.map_map]⟩

def actualOldOwnedPricedWordJoin432 (a b:ActualOldOwnedPricedWord432 F Read Chart Region)
    (z0:Chart):ActualOldOwnedPricedWord432 F Read Chart Region:=
  ⟨actualOldPricedWordJoin432 a.value b.value z0,a.letters++b.letters,
    by simp [actualOldPricedWordJoin432,a.erase,b.erase]⟩

def actualOldOwnedPricedDuhamelExpansion432 (z0:Chart):
    List (Region×List (ActualOldPricedNumberedWord432 F Read Chart))→
      List (ActualOldOwnedPricedWord432 F Read Chart Region)
  | []=>[⟨⟨fun _=>⟨(1,[]),[]⟩,[],fun _=>rfl,1,fun _=>by simp⟩,[],rfl⟩]
  | (r,u)::w=>u.flatMap (fun t=>(actualOldOwnedPricedDuhamelExpansion432 z0 w).map
      (actualOldOwnedPricedWordJoin432 (actualOldOwnedPricedWord432 r t) · z0))

theorem actualOldOwnedPricedDuhamelExpansion_erase432
    (z0:Chart)(regions:List (Region×List (ActualOldPricedNumberedWord432 F Read Chart))):
    (actualOldOwnedPricedDuhamelExpansion432 z0 regions).map (·.value)=
      actualOldPricedDuhamelExpansion432 z0 (regions.map Prod.snd):=by
  induction regions with
  | nil=>rfl
  | cons r rs ih=>
    rcases r with ⟨r,u⟩
    simp only [actualOldOwnedPricedDuhamelExpansion432,actualOldPricedDuhamelExpansion432,
      List.map_cons,List.map_flatMap,List.map_map]
    apply List.flatMap_congr_left
    intro t _
    simpa [actualOldOwnedPricedWordJoin432,actualOldOwnedPricedWord432,List.map_map,Function.comp_def] using
      congrArg (List.map (actualOldPricedWordJoin432 t · z0)) ih

def actualOldComparisonSignOccurrences432 (w:ActualOldOwnedPricedWord432 F Read Chart Region)
    (a:SignedSlot F):Finset (Fin w.letters.length):=
  Finset.univ.filter (fun i=>(w.letters.get i).2=a)

theorem actualOldComparisonSignOccurrences_nonempty432
    (w:ActualOldOwnedPricedWord432 F Read Chart Region)(a:SignedSlot F)(ha:a∈w.value.raw):
    (actualOldComparisonSignOccurrences432 w a).Nonempty:=by
  rw [←w.erase,List.mem_map] at ha
  obtain ⟨b,hb,he⟩:=ha
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hb
  exact ⟨i,by simp [actualOldComparisonSignOccurrences432,hi,he]⟩

def actualOldComparisonSurvivorFirst432 (w:ActualOldOwnedPricedWord432 F Read Chart Region)
    (a:SignedSlot F)(ha:a∈w.value.raw):Fin w.letters.length:=
  (actualOldComparisonSignOccurrences432 w a).min'
    (actualOldComparisonSignOccurrences_nonempty432 w a ha)

theorem actualOldComparisonSurvivorFirst_mem432 (w:ActualOldOwnedPricedWord432 F Read Chart Region)
    (a:SignedSlot F)(ha:a∈w.value.raw):
    (w.letters.get (actualOldComparisonSurvivorFirst432 w a ha)).2=a:=by
  have hh:actualOldComparisonSurvivorFirst432 w a ha∈actualOldComparisonSignOccurrences432 w a:=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hh).2

theorem actualOldComparisonSurvivorFirst_le432 (w:ActualOldOwnedPricedWord432 F Read Chart Region)
    (a:SignedSlot F)(ha:a∈w.value.raw)(i:Fin w.letters.length)(hi:(w.letters.get i).2=a):
    actualOldComparisonSurvivorFirst432 w a ha≤i:=by
  apply Finset.min'_le
  simp [actualOldComparisonSignOccurrences432,hi]

def actualOldComparisonSurvivorRegion432 (w:ActualOldOwnedPricedWord432 F Read Chart Region)
    (a:SignedSlot F)(ha:a∈w.value.raw):Region:=
  (w.letters.get (actualOldComparisonSurvivorFirst432 w a ha)).1

end
end Step17Source.Occupied.Marked
