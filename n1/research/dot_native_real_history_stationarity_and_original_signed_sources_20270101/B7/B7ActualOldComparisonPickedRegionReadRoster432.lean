import ActualOldComparisonOwnedOriginalRoster432

/-! Exact per-region read decoration of each actual numbered picked
chronological product. Preserve identities even empty raw-word
terms, whose guard/path reads may be nonempty. This is the SAME
reversed ordered list expansion as actual Lw, not all possible
terms of a region and not only surviving CAR slots. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {F Read Chart Region:Type}[Fintype F][DecidableEq F][LinearOrder F]

structure ActualOldPickedRegionReadWord432(F Read Chart Region:Type) where
  value:ActualOldPricedNumberedWord432 F Read Chart
  picked:List (Region×ActualOldPricedNumberedWord432 F Read Chart)

def actualOldPickedRegionReadWordJoin432(z0:Chart)
    (r:Region)(t:ActualOldPricedNumberedWord432 F Read Chart)
    (q:ActualOldPickedRegionReadWord432 F Read Chart Region):
    ActualOldPickedRegionReadWord432 F Read Chart Region:=
  ⟨actualOldPricedWordJoin432 t q.value z0,(r,t)::q.picked⟩

def actualOldPickedRegionReadWordExpansion432(z0:Chart):
    List (Region×List (ActualOldPricedNumberedWord432 F Read Chart))→
      List (ActualOldPickedRegionReadWord432 F Read Chart Region)
  | []=>[⟨⟨fun _=>⟨(1,[]),[]⟩,[],fun _=>rfl,1,fun _=>by simp⟩,[]⟩]
  | (r,u)::w=>u.flatMap fun t=>
    (actualOldPickedRegionReadWordExpansion432 z0 w).map
      (actualOldPickedRegionReadWordJoin432 z0 r t)

theorem actualOldPickedRegionReadWordValue432(z0:Chart)
    (rs:List (Region×List (ActualOldPricedNumberedWord432 F Read Chart))):
    (actualOldPickedRegionReadWordExpansion432 z0 rs).map (·.value)=
      actualOldPricedDuhamelExpansion432 z0 (rs.map Prod.snd):=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    rcases r with ⟨r,u⟩
    simp only [actualOldPickedRegionReadWordExpansion432,actualOldPricedDuhamelExpansion432,
      List.map_cons,List.map_flatMap,List.map_map]
    apply List.flatMap_congr_left
    intro t _
    simpa [actualOldPickedRegionReadWordJoin432,List.map_map,Function.comp_def] using
      congrArg (List.map (actualOldPricedWordJoin432 t · z0)) ih

theorem actualOldPickedRegionReadWordReads432(z0 z:Chart)
    (rs:List (Region×List (ActualOldPricedNumberedWord432 F Read Chart)))
    (q:ActualOldPickedRegionReadWord432 F Read Chart Region)
    (h:q∈actualOldPickedRegionReadWordExpansion432 z0 rs):
    (q.value.word z).reads=(q.picked.flatMap fun t=>(t.2.word z).reads):=by
  induction rs generalizing q with
  | nil=>simp [actualOldPickedRegionReadWordExpansion432] at h;subst q;rfl
  | cons r rs ih=>
    rcases r with ⟨r,u⟩
    simp only [actualOldPickedRegionReadWordExpansion432,List.mem_flatMap,List.mem_map] at h
    obtain ⟨t,ht,p,hp,rfl⟩:=h
    simp [actualOldPickedRegionReadWordJoin432,actualOldPricedWordJoin432,
      actualOldDuhamelReadWordJoin432,ih p hp]

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "ORead"=>OldPhysicalRead (N:=N)(M:=M)
variable [LinearOrder (Slot N.val)][DecidableEq Region]
variable (z0:Chart)
variable (regions:List (Region×List(ActualOldPricedNumberedWord432 (Slot N.val) ORead Chart)))
local notation "Picked"=>actualOldPickedRegionReadWordExpansion432 z0 regions.reverse
local notation "Lw"=>actualOldDressedCommonChartWords432 (N:=N)(M:=M) z0 (regions.map Prod.snd)

theorem actualOldPickedRegionReadWordLength432:Picked.length=Lw.count:=by
  have h:=congrArg List.length (actualOldPickedRegionReadWordValue432 z0 regions.reverse)
  simpa [actualOldDressedCommonChartWords432,List.map_reverse] using h

def actualOldPickedRegionReadWordAt432(i:Fin Lw.count):=
  Picked.get ⟨i.val,(actualOldPickedRegionReadWordLength432 z0 regions).symm ▸ i.isLt⟩

theorem actualOldPickedRegionReadWordAtValue432(i:Fin Lw.count)(z:Chart):
    (actualOldPickedRegionReadWordAt432 z0 regions i).value.word z=Lw.word i z:=by
  unfold actualOldPickedRegionReadWordAt432 actualOldDressedCommonChartWords432
  rw [←List.map_reverse,
    ←actualOldPickedRegionReadWordValue432 z0 regions.reverse,List.get_map]

def actualOldSelectedComparisonRegionReads432(i:Fin Lw.count)(r:Region)(z:Chart):List ORead:=
  (((actualOldPickedRegionReadWordAt432 z0 regions i).picked.filter
    fun p=>p.1=r).flatMap fun p=>(p.2.word z).reads)

/-- At the exact same numbered Lw term the concatenated per-region
read occurrences equal the original whole raw word, including
zero-letter pieces. No change to CAR, coefficient or price. -/
theorem actualOldPickedRegionReadWordAtWhole432(i:Fin Lw.count)(z:Chart):
    ((actualOldPickedRegionReadWordAt432 z0 regions i).value.word z).reads=
      (actualOldPickedRegionReadWordAt432 z0 regions i).picked.flatMap fun p=>(p.2.word z).reads:=
  actualOldPickedRegionReadWordReads432 z0 z regions.reverse _
    (List.get_mem _)

end
end Step17Source.Occupied.Marked
