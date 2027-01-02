import Mathlib.Data.List.Nodup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Basic

/-! Literal finite ordered paired recurrence: retain both
the original ordinal and the actual chosen original region
word at the SAME global row. No numerical word comparison. -/
namespace ActualStrictPickedRegionOrdinalJan02
variable {R X:Type}(join:X→X→X)(unit:X)

def entries(xs:List X):List (ℕ×X):=List.ofFn (fun i:Fin xs.length=>(i.val,xs.get i))

theorem entriesErase(xs:List X):(entries xs).map Prod.snd=xs:=by
  unfold entries
  rw [List.map_ofFn]
  exact List.ofFn_getElem

def ordRows:List (List X)→List (List ℕ×X)
  | []=>[([],unit)]
  | xs::rs=>(entries xs).flatMap fun i=>
      (ordRows rs).map (fun q=>(i.1::q.1,join i.2 q.2))

def pickedRows:List (R×List X)→List (List (R×X)×X)
  | []=>[([],unit)]
  | (r,xs)::rs=>xs.flatMap fun x=>
      (pickedRows rs).map (fun q=>((r,x)::q.1,join x q.2))

def bothRows:List (R×List X)→List ((List ℕ×List (R×X))×X)
  | []=>[(([],[]),unit)]
  | (r,xs)::rs=>(entries xs).flatMap fun i=>
      (bothRows rs).map fun q=>((i.1::q.1.1,(r,i.2)::q.1.2),join i.2 q.2)

def ordProject(x:(List ℕ×List (R×X))×X):List ℕ×X:=(x.1.1,x.2)
def pickedProject(x:(List ℕ×List (R×X))×X):List (R×X)×X:=(x.1.2,x.2)

theorem bothOrdinalProjection(rs:List (R×List X)):
    (bothRows join unit rs).map ordProject =
      ordRows join unit (rs.map Prod.snd):=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    rcases r with ⟨r,xs⟩
    simp only [bothRows,ordRows,List.map_cons,List.map_flatMap,List.map_map]
    rw [←ih]
    simp only [List.map_map]
    rfl

theorem bothPickedProjection(rs:List (R×List X)):
    (bothRows join unit rs).map pickedProject=pickedRows join unit rs:=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    rcases r with ⟨r,xs⟩
    simp only [bothRows,pickedRows,List.map_flatMap,List.map_map]
    have hrow:∀i:ℕ×X,
      (bothRows join unit rs).map
        (pickedProject ∘ fun q=>((i.1::q.1.1,(r,i.2)::q.1.2),join i.2 q.2)) =
      (pickedRows join unit rs).map (fun q=>((r,i.2)::q.1,join i.2 q.2)):=by
      intro i
      rw [←ih,List.map_map]
      rfl
    simp_rw [hrow]
    calc
      _ = ((entries xs).map Prod.snd).flatMap (fun x=>
          (pickedRows join unit rs).map (fun q=>((r,x)::q.1,join x q.2))) := by
            simp [List.flatMap_map,Function.comp_def]
      _ = _:=by rw [entriesErase]

/-- Exact positional choice receipts, retaining original
region names even for identical or empty-valued words. -/
def validPicks:List (R×List X)→List ℕ→List (R×X)→Prop
  | [],[],[]=>True
  | (r,xs)::rs,i::is,(s,x)::ps=>r=s∧xs[i]?=some x∧validPicks rs is ps
  | _,_,_=>False

theorem entriesRead(xs:List X)(i:ℕ×X)(hi:i∈entries xs):xs[i.1]?=some i.2:=by
  unfold entries at hi
  obtain ⟨j,hj⟩:=List.mem_ofFn.mp hi
  rw [←hj]
  simp [List.getElem?_eq_getElem j.isLt]

theorem bothRowsValid(rs:List (R×List X))(q:(List ℕ×List (R×X))×X)
    (h:q∈bothRows join unit rs):validPicks rs q.1.1 q.1.2:=by
  induction rs generalizing q with
  | nil=>simp [bothRows] at h;subst q;trivial
  | cons r rs ih=>
    rcases r with ⟨r,xs⟩
    simp only [bothRows,List.mem_flatMap,List.mem_map] at h
    obtain ⟨i,hi,t,ht,rfl⟩:=h
    exact ⟨rfl,entriesRead xs i hi,ih t ht⟩

theorem ordinalLength(rs:List (R×List X)):
    (bothRows join unit rs).length=(ordRows join unit (rs.map Prod.snd)).length:=by
  simpa using congrArg List.length (bothOrdinalProjection join unit rs)

theorem pickedLength(rs:List (R×List X)):
    (bothRows join unit rs).length=(pickedRows join unit rs).length:=by
  simpa using congrArg List.length (bothPickedProjection join unit rs)

theorem commonIndexValid(rs:List (R×List X))(i:Fin (bothRows join unit rs).length):
    validPicks rs
      ((ordRows join unit (rs.map Prod.snd)).get (Fin.cast (ordinalLength join unit rs) i)).1
      ((pickedRows join unit rs).get (Fin.cast (pickedLength join unit rs) i)).1 :=by
  have ho:=congrArg (fun xs:List (List ℕ×X)=>xs[(i:ℕ)]?)
    (bothOrdinalProjection join unit rs)
  have hp:=congrArg (fun xs:List (List (R×X)×X)=>xs[(i:ℕ)]?)
    (bothPickedProjection join unit rs)
  have hiO:(i:ℕ)<(ordRows join unit (rs.map Prod.snd)).length:=
    ordinalLength join unit rs ▸ i.isLt
  have hiP:(i:ℕ)<(pickedRows join unit rs).length:=
    pickedLength join unit rs ▸ i.isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,
    Option.map_some,List.getElem?_eq_getElem hiO,List.getElem?_eq_getElem hiP,
    Option.some.injEq] at ho hp
  have h:=bothRowsValid join unit rs ((bothRows join unit rs).get i) (List.get_mem _ _)
  change validPicks rs ((ordRows join unit (rs.map Prod.snd))[(i:ℕ)]).1
    ((pickedRows join unit rs)[(i:ℕ)]).1
  rw [←ho,←hp]
  exact h

end ActualStrictPickedRegionOrdinalJan02
#print axioms ActualStrictPickedRegionOrdinalJan02.bothOrdinalProjection
#print axioms ActualStrictPickedRegionOrdinalJan02.bothPickedProjection
#print axioms ActualStrictPickedRegionOrdinalJan02.bothRowsValid
#print axioms ActualStrictPickedRegionOrdinalJan02.commonIndexValid
