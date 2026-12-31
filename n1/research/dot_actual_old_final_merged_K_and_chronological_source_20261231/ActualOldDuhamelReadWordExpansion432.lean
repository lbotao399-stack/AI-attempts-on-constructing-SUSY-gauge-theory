import ActualOldSelectedHybridDuhamelRegion432
import ActualComparisonRegionProductRadius432

/-! Literal original selected Duhamel region-term choice
before whole comparison CAR exteriorization. The same ordered
actual chosen words are expanded with their full numerical
and guard reads, including deleted raw slots. This is the
missing source-level distinction from taking an absolute
value after the whole signed comparison sum. -/
namespace Step17Source.Occupied.Marked
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {F Read:Type}[Fintype F][DecidableEq F][LinearOrder F]

structure ActualOldDuhamelReadWord432(F Read:Type) where
  term:PhysicalComparisonTerm F
  reads:List Read

def ActualOldSelectedDuhamelRegion432.readWordTerms
    (R:ActualOldSelectedDuhamelRegion432 F Read)(J:Matrix F F ℂ):
    List (ActualOldDuhamelReadWord432 F Read):=
  R.terms.map (fun p=>⟨actualOldSameBareDuhamelTerm432
      R.newest R.older R.samePath J p,
    p.flatMap (actualOldSameBareDuhamelReads432 R.newest R.older
      R.newestReads R.olderReads R.samePath)++R.guardReads⟩)

theorem actualOldDuhamelReadWordTerms_forget432
    (R:ActualOldSelectedDuhamelRegion432 F Read)(J:Matrix F F ℂ):
    (R.readWordTerms J).map ActualOldDuhamelReadWord432.term=R.wordTerms J:=by
  simp [ActualOldSelectedDuhamelRegion432.readWordTerms,
    ActualOldSelectedDuhamelRegion432.wordTerms,List.map_map]

def actualOldDuhamelReadWordJoin432(a b:ActualOldDuhamelReadWord432 F Read):
    ActualOldDuhamelReadWord432 F Read:=
  ⟨actualComparisonTermJoin432 a.term b.term,a.reads++b.reads⟩

def actualOldDuhamelReadWordExpansion432 :
    List (List (ActualOldDuhamelReadWord432 F Read))→List (ActualOldDuhamelReadWord432 F Read)
  | []=>[⟨(1,[]),[]⟩]
  | u::w=>u.flatMap fun t=>(actualOldDuhamelReadWordExpansion432 w).map
      (actualOldDuhamelReadWordJoin432 t)

theorem actualOldDuhamelReadWordExpansion_forget432
    (regions:List (List (ActualOldDuhamelReadWord432 F Read))):
    (actualOldDuhamelReadWordExpansion432 regions).map ActualOldDuhamelReadWord432.term=
      actualComparisonRegionExpansion432
        (regions.map (fun r=>r.map ActualOldDuhamelReadWord432.term)):=by
  induction regions with
  | nil=>rfl
  | cons u w ih=>
    simp only [actualOldDuhamelReadWordExpansion432,actualComparisonRegionExpansion432,
      List.map_cons,List.map_flatMap,List.flatMap_map,List.map_map]
    apply List.flatMap_congr_left
    intro t _
    simpa only [actualOldDuhamelReadWordJoin432,List.map_map,Function.comp_def] using
      congrArg (List.map (actualComparisonTermJoin432 t.term)) ih

/-- Keep original region order Q_k ... Q_1. Each record
is one selected physical term from each actual region,
with its own original complete read word; no product of
separately exteriorized regions. -/
def actualOldSelectedDuhamelReadWordRoster432
    (regions:List (ActualOldSelectedDuhamelRegion432 F Read))(J:Matrix F F ℂ):
    List (ActualOldDuhamelReadWord432 F Read):=
  actualOldDuhamelReadWordExpansion432 (regions.reverse.map (fun R=>R.readWordTerms J))

theorem actualOldSelectedDuhamelReadWordRoster_forget432
    (regions:List (ActualOldSelectedDuhamelRegion432 F Read))(J:Matrix F F ℂ):
    (actualOldSelectedDuhamelReadWordRoster432 regions J).map ActualOldDuhamelReadWord432.term=
      actualComparisonRegionExpansion432 (regions.reverse.map (fun R=>R.wordTerms J)):=by
  rw [actualOldSelectedDuhamelReadWordRoster432,actualOldDuhamelReadWordExpansion_forget432]
  simp [List.map_map,actualOldDuhamelReadWordTerms_forget432]

theorem actualOldSelectedDuhamelComparison_readWordSum432
    (regions:List (ActualOldSelectedDuhamelRegion432 F Read))(J:Matrix F F ℂ):
    actualOldSelectedDuhamelComparison432 regions J=
      ((actualOldSelectedDuhamelReadWordRoster432 regions J).map
        (fun t=>t.term.1 • actualComparisonCanonicalSymbol t.term.2)).sum:=by
  unfold actualOldSelectedDuhamelComparison432
  rw [actualComparisonRegionExpansion_symbol432,
    ←actualOldSelectedDuhamelReadWordRoster_forget432 regions J,List.map_map]
  rfl

end
end Step17Source.Occupied.Marked
