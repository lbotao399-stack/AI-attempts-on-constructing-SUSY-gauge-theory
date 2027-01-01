import Mathlib.Data.Complex.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Pairwise

/-! Literal original canonical open word recursion extracted
unchanged from OriginalActualCanonicalOpenWord851, plus tagged
position refinement. Avoid duplicate definitions on full DAG. -/
namespace XuGap.ActualCanonicalOpenWord851
noncomputable section
variable {S:Type*}[LinearOrder S]
def insertOpen (i:S):List S→Option (ℂ×List S)
  | []=>some (1,[i])
  | j::rest=>if i=j then none else
      if i<j then some (1,i::j::rest) else
        (insertOpen i rest).map (fun t=>(-t.1,j::t.2))

def actualCanonicalOpen : List S→Option (ℂ×List S)
  | []=>some (1,[])
  | i::rest=>(actualCanonicalOpen rest).bind (fun t=>
      (insertOpen i t.2).map (fun q=>(t.1*q.1,q.2)))

end
end XuGap.ActualCanonicalOpenWord851

noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualCanonicalOpenWord851
variable {I S:Type*}[LinearOrder S]

def actualTaggedCanonicalInsert432 (key:I→S)(i:I):List I→Option (ℂ×List I)
  | []=>some (1,[i])
  | j::rest=>if key i=key j then none else
      if key i<key j then some (1,i::j::rest) else
        (actualTaggedCanonicalInsert432 key i rest).map (fun t=>(-t.1,j::t.2))

def actualTaggedCanonicalOpen432 (key:I→S):List I→Option (ℂ×List I)
  | []=>some (1,[])
  | i::rest=>(actualTaggedCanonicalOpen432 key rest).bind (fun t=>
      (actualTaggedCanonicalInsert432 key i t.2).map (fun q=>(t.1*q.1,q.2)))

def actualTaggedCanonicalForget432 (key:I→S)(t:ℂ×List I):ℂ×List S:=
  (t.1,t.2.map key)

theorem actualTaggedCanonicalInsertForget432 (key:I→S)(i:I)(l:List I):
    (actualTaggedCanonicalInsert432 key i l).map (actualTaggedCanonicalForget432 key)=
      insertOpen (key i) (l.map key):=by
  induction l with
  | nil=>rfl
  | cons j l ih=>
    simp only [actualTaggedCanonicalInsert432,List.map_cons,insertOpen]
    split
    · rfl
    · split
      · rfl
      · rw [←ih]
        simp [Option.map_map,Function.comp_def,actualTaggedCanonicalForget432]

theorem actualTaggedCanonicalOpenForget432 (key:I→S)(l:List I):
    (actualTaggedCanonicalOpen432 key l).map (actualTaggedCanonicalForget432 key)=
      actualCanonicalOpen (l.map key):=by
  induction l with
  | nil=>rfl
  | cons i l ih=>
    simp only [actualTaggedCanonicalOpen432,List.map_cons,actualCanonicalOpen,←ih]
    cases ht:actualTaggedCanonicalOpen432 key l with
    | none=>rfl
    | some t=>
      simp only [Option.bind_some,Option.map_some,actualTaggedCanonicalForget432]
      rw [←actualTaggedCanonicalInsertForget432 key i t.2]
      simp [Option.map_map,Function.comp_def,actualTaggedCanonicalForget432]

theorem actualTaggedCanonicalInsertPerm432 (key:I→S)(i:I)(l:List I)(z:ℂ)(r:List I)
    (h:actualTaggedCanonicalInsert432 key i l=some (z,r)):r.Perm (i::l):=by
  induction l generalizing z r with
  | nil=>
    simp [actualTaggedCanonicalInsert432] at h
    obtain ⟨_,rfl⟩:=h
    exact List.Perm.refl _
  | cons j l ih=>
    by_cases hEq:key i=key j
    · simp [actualTaggedCanonicalInsert432,hEq] at h
    · by_cases hLt:key i<key j
      · simp [actualTaggedCanonicalInsert432,hEq,hLt] at h
        obtain ⟨_,rfl⟩:=h
        exact List.Perm.refl _
      · rw [actualTaggedCanonicalInsert432,if_neg hEq,if_neg hLt] at h
        cases hz:actualTaggedCanonicalInsert432 key i l with
        | none=>simp [hz] at h
        | some t=>
          rcases t with ⟨a,b⟩
          simp [hz] at h
          obtain ⟨_,rfl⟩:=h
          exact ((ih a b hz).cons j).trans (List.Perm.swap i j l)

theorem actualTaggedCanonicalOpenPerm432 (key:I→S)(l:List I)(z:ℂ)(r:List I)
    (h:actualTaggedCanonicalOpen432 key l=some (z,r)):r.Perm l:=by
  induction l generalizing z r with
  | nil=>
    simp [actualTaggedCanonicalOpen432] at h
    obtain ⟨_,rfl⟩:=h
    exact List.Perm.refl _
  | cons i l ih=>
    rw [actualTaggedCanonicalOpen432] at h
    cases ht:actualTaggedCanonicalOpen432 key l with
    | none=>simp [ht] at h
    | some t=>
      rcases t with ⟨a,b⟩
      have hp:=ih a b ht
      cases hi:actualTaggedCanonicalInsert432 key i b with
      | none=>simp [ht,hi] at h
      | some q=>
        rcases q with ⟨c,w⟩
        simp [ht,hi] at h
        obtain ⟨_,rfl⟩:=h
        exact (actualTaggedCanonicalInsertPerm432 key i b c w hi).trans (hp.cons i)

theorem actualTaggedCanonicalOpenComponentLength432 {Y:Type*}[DecidableEq Y]
    (key:I→S)(component:I→Y)(Γ:Y)(l:List I)(z:ℂ)(r:List I)
    (h:actualTaggedCanonicalOpen432 key l=some (z,r)):
    (r.filter (fun i=>component i=Γ)).length=
      (l.filter (fun i=>component i=Γ)).length:=
  ((actualTaggedCanonicalOpenPerm432 key l z r h).filter _).length_eq

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualTaggedCanonicalOpenForget432
#print axioms Step17Source.Occupied.HardTwo.actualTaggedCanonicalOpenComponentLength432

