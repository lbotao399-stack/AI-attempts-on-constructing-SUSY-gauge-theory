import ActualOldDuhamelReadWordExpansion432
import ActualOldComparisonOwnedOriginalRoster432
import Mathlib.Data.List.OfFn

/-! Exact list-product ordinal decoration before erasing to raw
Duhamel words. Empty words and equal numerical values retain local
original list-position identities. Source-only candidate. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {X:Type}(join:X→X→X)(unit:X)

def actualExplicitPlainRegionProductJan02 : List(List X)→List X
  | []=>[unit]
  | xs::rs=>xs.flatMap (fun x=>(actualExplicitPlainRegionProductJan02 rs).map (join x))

def actualExplicitRegionalOrdinalProductJan02 : List(List X)→List (List ℕ×X)
  | []=>[([],unit)]
  | xs::rs=>(List.finRange xs.length).flatMap (fun i=>
    (actualExplicitRegionalOrdinalProductJan02 rs).map (fun q=>(i.val::q.1,join (xs.get i) q.2)))

/-- Numeric/raw output list in its EXACT old order. No dedup of
identical entries, since their original regional ordinals differ. -/
theorem actualExplicitRegionalOrdinalEraseJan02(rs:List(List X)):
    (actualExplicitRegionalOrdinalProductJan02 join unit rs).map Prod.snd=
      actualExplicitPlainRegionProductJan02 join unit rs:=by
  induction rs with
  | nil=>rfl
  | cons xs rs ih=>
    simp only [actualExplicitRegionalOrdinalProductJan02,actualExplicitPlainRegionProductJan02,
      List.map_flatMap,List.map_map,Function.comp_def]
    rw [show (List.finRange xs.length).map xs.get=xs from by
      simpa [List.finRange] using (List.ofFn_getElem (l:=xs))]
    simp [ih,List.flatMap_map,List.map_map,Function.comp_def]

end
end Step17Source.Occupied.Marked
