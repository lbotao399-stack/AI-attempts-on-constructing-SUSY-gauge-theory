import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Basic

namespace ActualExplicitStrictRegionalOrdinalsJan02
variable {X:Type}(join:X→X→X)(unit:X)

def entries (xs:List X):List (ℕ×X):=
  List.ofFn (fun i:Fin xs.length=>(i.val,xs.get i))

theorem entriesErase(xs:List X):(entries xs).map Prod.snd=xs:=by
  unfold entries
  rw [List.map_ofFn]
  exact List.ofFn_getElem

def originalRows : List (List X)→List X
  | []=>[unit]
  | xs::rs=>xs.flatMap (fun x=>(originalRows rs).map (join x))

def ordinalRows : List (List X)→List (List ℕ×X)
  | []=>[([],unit)]
  | xs::rs=>(entries xs).flatMap (fun i=>
    (ordinalRows rs).map (fun q=>(i.1::q.1,join i.2 q.2)))

theorem ordinalErase(rs:List (List X)):
    (ordinalRows join unit rs).map Prod.snd=originalRows join unit rs:=by
  induction rs with
  | nil=>rfl
  | cons xs rs ih=>
    simp only [ordinalRows,originalRows,List.map_flatMap,List.map_map,Function.comp_def]
    have hrow:∀i:ℕ×X,
      (ordinalRows join unit rs).map (fun q=>join i.2 q.2)=
      (originalRows join unit rs).map (join i.2):=by
      intro i
      rw [←ih,List.map_map]
      rfl
    simp_rw [hrow]
    calc
      _ = ((entries xs).map Prod.snd).flatMap (fun x => (originalRows join unit rs).map (join x)) := by
        simp [List.flatMap_map, Function.comp_def]
      _ = _ := by rw [entriesErase]

theorem ordinalLength(rs:List (List X)):
    (ordinalRows join unit rs).length=(originalRows join unit rs).length:=by
  have h:=congrArg List.length (ordinalErase join unit rs)
  simpa using h

end ActualExplicitStrictRegionalOrdinalsJan02
#print axioms ActualExplicitStrictRegionalOrdinalsJan02.entriesErase
#print axioms ActualExplicitStrictRegionalOrdinalsJan02.ordinalErase
#print axioms ActualExplicitStrictRegionalOrdinalsJan02.ordinalLength
