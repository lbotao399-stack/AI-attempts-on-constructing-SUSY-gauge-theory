import Mathlib.Data.List.Nodup
import Mathlib.Data.List.FinRange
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

theorem entriesNodup(xs:List X):(entries xs).Nodup:=by
  unfold entries
  apply List.nodup_ofFn_ofInjective
  intro a b h
  exact Fin.ext (congrArg Prod.fst h)

/-- The exact numbered original product has distinct complete
choice lists even when all original values coincide. -/
theorem ordinalLabelsNodup(rs:List (List X)):
    ((ordinalRows join unit rs).map Prod.fst).Nodup:=by
  induction rs with
  | nil=>simp [ordinalRows]
  | cons xs rs ih=>
    simp only [ordinalRows,List.map_flatMap,List.map_map,Function.comp_def]
    have hrow:∀i:ℕ×X,
      (ordinalRows join unit rs).map (fun q=>i.1::q.1)=
      ((ordinalRows join unit rs).map Prod.fst).map (List.cons i.1):=by
      intro i
      simp [List.map_map,Function.comp_def]
    simp_rw [hrow]
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _=>ih.map (fun a b h=>List.cons.inj h |>.2),?_⟩
    have hentries: (entries xs).Pairwise (fun a b=>a.1≠b.1):=by
      unfold entries
      rw [List.pairwise_ofFn]
      intro i j hij
      exact Nat.ne_of_lt hij
    apply hentries.imp
    intro a b hab v hva hvb
    obtain ⟨x,_,hx⟩:=List.mem_map.mp hva
    obtain ⟨y,_,hy⟩:=List.mem_map.mp hvb
    exact hab (List.cons.inj (hx.trans hy.symm)).1

theorem ordinalLabelIndexInjective(rs:List (List X)):
    Function.Injective (fun i:Fin (ordinalRows join unit rs).length=>
      ((ordinalRows join unit rs).get i).1):=by
  have h:=ordinalLabelsNodup join unit rs
  intro i j hij
  apply Fin.ext
  -- Use the original nodup finite index injection.
  have hi:i.val<((ordinalRows join unit rs).map Prod.fst).length:=by simpa using i.isLt
  have hj:j.val<((ordinalRows join unit rs).map Prod.fst).length:=by simpa using j.isLt
  exact (h.getElem_inj_iff (hi:=hi) (hj:=hj)).mp (by simpa using hij)

theorem ordinalLabelsValid(rs:List (List X))(v:List ℕ×X)
    (hv:v∈ordinalRows join unit rs):
    List.Forall₂ (fun (i:ℕ) (xs:List X)=>i<xs.length) v.1 rs:=by
  induction rs generalizing v with
  | nil=>
    simp [ordinalRows] at hv
    subst v
    exact List.Forall₂.nil
  | cons xs rs ih=>
    simp only [ordinalRows,List.mem_flatMap,List.mem_map] at hv
    obtain ⟨e,he,w,hw,rfl⟩:=hv
    unfold entries at he
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp he
    exact List.Forall₂.cons i.isLt (ih w hw)

theorem ordinalLabelsLength(rs:List (List X))(v:List ℕ×X)
    (hv:v∈ordinalRows join unit rs):v.1.length=rs.length:=
  (ordinalLabelsValid join unit rs v hv).length_eq

/-- Every complete valid ordered region ordinal list is present
in the original literal product. Thus combining valid local
region-choice fibers never requires searching outside completions. -/
theorem ordinalLabelsComplete(rs:List (List X))(ords:List ℕ)
    (h:List.Forall₂ (fun (i:ℕ) (xs:List X)=>i<xs.length) ords rs):
    ∃v∈ordinalRows join unit rs,v.1=ords:=by
  induction h with
  | nil=>exact ⟨([],unit),by simp [ordinalRows],rfl⟩
  | @cons i xs is rss hi ht ih=>
    obtain ⟨v,hv,he⟩:=ih
    let e:Fin xs.length:=⟨i,hi⟩
    refine ⟨(i::v.1,join (xs.get e) v.2),?_,by rw [he]⟩
    simp only [ordinalRows,List.mem_flatMap,List.mem_map]
    refine ⟨(i,xs.get e),?_,v,hv,rfl⟩
    unfold entries
    exact List.mem_ofFn.mpr ⟨e,rfl⟩

theorem ordinalLabelIndexExists(rs:List (List X))(ords:List ℕ)
    (h:List.Forall₂ (fun (i:ℕ) (xs:List X)=>i<xs.length) ords rs):
    ∃i:Fin (ordinalRows join unit rs).length,
      ((ordinalRows join unit rs).get i).1=ords:=by
  obtain ⟨v,hv,he⟩:=ordinalLabelsComplete join unit rs ords h
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hv
  exact ⟨i,(congrArg Prod.fst hi).trans he⟩

/-- Once a genuine ordinal in every retained original
region is fixed, the literal original flatMap recursion
contains exactly one term, including empty region lists. -/
theorem originalSingletonRowsCount(ws:List X):
    (originalRows join unit (ws.map (fun w=>[w]))).length=1:=by
  induction ws with
  | nil=>rfl
  | cons w ws ih=>simp [originalRows,ih]

theorem ordinalSingletonRowsCount(ws:List X):
    (ordinalRows join unit (ws.map (fun w=>[w]))).length=1:=by
  rw [ordinalLength,originalSingletonRowsCount]

end ActualExplicitStrictRegionalOrdinalsJan02
#print axioms ActualExplicitStrictRegionalOrdinalsJan02.entriesErase
#print axioms ActualExplicitStrictRegionalOrdinalsJan02.ordinalErase
#print axioms ActualExplicitStrictRegionalOrdinalsJan02.ordinalLength

#print axioms ActualExplicitStrictRegionalOrdinalsJan02.ordinalLabelsNodup
#print axioms ActualExplicitStrictRegionalOrdinalsJan02.ordinalLabelIndexInjective

#print axioms ActualExplicitStrictRegionalOrdinalsJan02.ordinalLabelsValid
#print axioms ActualExplicitStrictRegionalOrdinalsJan02.ordinalLabelsLength

#print axioms ActualExplicitStrictRegionalOrdinalsJan02.ordinalLabelsComplete
#print axioms ActualExplicitStrictRegionalOrdinalsJan02.ordinalLabelIndexExists

#print axioms ActualExplicitStrictRegionalOrdinalsJan02.originalSingletonRowsCount
#print axioms ActualExplicitStrictRegionalOrdinalsJan02.ordinalSingletonRowsCount
