import Step05ActualComparisonTaggedOriginalSymbol432
import Step05ActualWholeComparisonRegionChoices432

/-! Actual ordered region-origin choice refinement before one
whole comparison symbol. Keep each numbered region and each
within-region signed slot position. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open OriginalActualThreeListArgumentMatrices948
variable {F:Type*}[DecidableEq F]

def actualComparisonRegionOriginChoices432 :
    List (List (PhysicalComparisonTerm F))→List (List (PhysicalComparisonTerm F))
  | []=>[[]]
  | a::rest=>a.flatMap fun t=>(actualComparisonRegionOriginChoices432 rest).map (List.cons t)

def actualComparisonRegionOriginJoin432 :
    List (PhysicalComparisonTerm F)→PhysicalComparisonTerm F
  | []=>(1,[])
  | t::ts=>actualComparisonTermJoin432 t (actualComparisonRegionOriginJoin432 ts)

theorem actualComparisonRegionOriginChoicesExact432 (l:List (List (PhysicalComparisonTerm F))):
    (actualComparisonRegionOriginChoices432 l).map actualComparisonRegionOriginJoin432=
      actualComparisonRegionChoices432 l:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    simp only [actualComparisonRegionOriginChoices432,actualComparisonRegionChoices432,
      List.map_flatMap,List.map_map,Function.comp_def,actualComparisonRegionOriginJoin432]
    congr 1
    funext t
    rw [←ih,List.map_map]
    rfl

abbrev ActualComparisonOriginSlot432 (F:Type*):=ℕ×ℕ×SignedSlot F

def actualComparisonRegionOriginSlots432 (k:ℕ):
    List (PhysicalComparisonTerm F)→List (ActualComparisonOriginSlot432 F)
  | []=>[]
  | t::ts=>(t.2.zipIdx.map fun p=>(k,p.2,p.1))++
      actualComparisonRegionOriginSlots432 (k+1) ts

theorem actualComparisonRegionOriginSlotsForget432 (k:ℕ)(l:List (PhysicalComparisonTerm F)):
    (actualComparisonRegionOriginSlots432 k l).map (fun z=>z.2.2)=
      (actualComparisonRegionOriginJoin432 l).2:=by
  induction l generalizing k with
  | nil=>rfl
  | cons a l ih=>
    simp [actualComparisonRegionOriginSlots432,actualComparisonRegionOriginJoin432,
      actualComparisonTermJoin432,List.map_append,List.map_map,Function.comp_def,
      ih,List.zipIdx_map_fst]

theorem actualComparisonRegionOriginChoicesForall432
    (l:List (List (PhysicalComparisonTerm F)))(t:List (PhysicalComparisonTerm F))
    (ht:t∈actualComparisonRegionOriginChoices432 l):
    List.Forall₂ (fun r a=>a∈r) l t:=by
  induction l generalizing t with
  | nil=>
    have he:t=[]:=by simpa [actualComparisonRegionOriginChoices432] using ht
    subst t
    exact .nil
  | cons a l ih=>
    obtain ⟨b,hb,hm⟩:=List.mem_flatMap.mp (by simpa only
      [actualComparisonRegionOriginChoices432] using ht)
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hm
    exact .cons hb (ih r hr)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualComparisonRegionOriginChoicesExact432
#print axioms Step17Source.Occupied.Marked.actualComparisonRegionOriginSlotsForget432
