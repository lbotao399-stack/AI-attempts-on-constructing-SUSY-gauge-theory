import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Data.Fin.Tuple.Basic

/-! Literal ordered finite expansion used in
ActualCorrectedFiniteRegionWordsJan02. No numeric coefficient
in the original labels; duplicate numerical values do not
deduplicate distinct physical paths/branches. -/
namespace U07ActualRegionEnumerationCore
open Function
variable {A B:Type}

/-- Family flatten with an injective complete structural
output tag and injective within-tag argument, applied below
to the actual finite CAR/region enumeration. -/
theorem nodupFlattenTagged (xs:List A)(f:A→List B)
    (hx:xs.Nodup)(hf:∀a∈xs,(f a).Nodup)
    (hsep:∀a b:A,∀v∈f a,v∈f b→a=b):
    (xs.flatMap f).Nodup:=by
  apply List.nodup_flatMap.mpr
  refine ⟨hf,hx.imp ?_⟩
  intro a b hne v hv hw
  exact hne (hsep a b v hv hw)

def actualOrderedWordsExactJan02 (xs:List A):ℕ→List (List A)
  | 0=>[[]]
  | n+1=>xs.flatMap (fun x=>(actualOrderedWordsExactJan02 xs n).map (List.cons x))

def actualOrderedWordsThroughJan02 (xs:List A)(n:ℕ):List (List A):=
  (List.range (n+1)).flatMap (actualOrderedWordsExactJan02 xs)

theorem wordsLength (xs:List A)(n:ℕ)(w:List A)
    (hw:w∈actualOrderedWordsExactJan02 xs n):w.length=n:=by
  induction n generalizing w with
  | zero=>simpa [actualOrderedWordsExactJan02] using hw
  | succ n ih=>
      obtain ⟨a,_,ha⟩:=List.mem_flatMap.mp hw
      obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ha
      simp [ih v hv]

theorem wordsExactNodup (xs:List A)(hx:xs.Nodup)(n:ℕ):
    (actualOrderedWordsExactJan02 xs n).Nodup:=by
  induction n with
  | zero=>simp [actualOrderedWordsExactJan02]
  | succ n ih=>
      unfold actualOrderedWordsExactJan02
      apply nodupFlattenTagged _ _ hx
      · intro a _
        exact ih.map (fun a b h=>List.cons.inj h |>.2)
      · intro a b v hv hw
        obtain ⟨u,_,hu⟩:=List.mem_map.mp hv
        obtain ⟨z,_,hz⟩:=List.mem_map.mp hw
        exact (List.cons.inj (hu.trans hz.symm)).1

theorem wordsThroughNodup (xs:List A)(hx:xs.Nodup)(n:ℕ):
    (actualOrderedWordsThroughJan02 xs n).Nodup:=by
  unfold actualOrderedWordsThroughJan02
  apply nodupFlattenTagged _ _ List.nodup_range
  · intro k _
    exact wordsExactNodup xs hx k
  · intro a b v hv hw
    exact (wordsLength xs a v hv).symm.trans (wordsLength xs b v hw)

/-- Exact dependent finite product, the original chosen
conjugation route has one complete record per raw letter. -/
def actualFinWordChoicesJan02 : {n:ℕ}→{X:Fin n→Type}→(∀i,List (X i))→List (∀i,X i)
  | 0,_,_=>[fun i=>Fin.elim0 i]
  | n+1,_,xs=>(xs 0).flatMap fun a=>
      (actualFinWordChoicesJan02 (fun i:Fin n=>xs i.succ)).map (fun w=>Fin.cons a w)

theorem tupleChoicesNodup {n:ℕ}{X:Fin n→Type}(xs:∀i,List (X i))
    (hx:∀i,(xs i).Nodup):(actualFinWordChoicesJan02 xs).Nodup:=by
  induction n with
  | zero=>simp [actualFinWordChoicesJan02]
  | succ n ih=>
      unfold actualFinWordChoicesJan02
      apply nodupFlattenTagged _ _ (hx 0)
      · intro a _
        apply List.Nodup.map
        · intro u v h
          funext i
          exact congrFun h i.succ
        · exact ih (fun i:Fin n=>xs i.succ) (fun i=>hx i.succ)
      · intro a b v hv hw
        obtain ⟨u,_,hu⟩:=List.mem_map.mp hv
        obtain ⟨w,_,hw'⟩:=List.mem_map.mp hw
        have h:=congrFun (hu.trans hw'.symm) 0
        simpa using h

#print axioms nodupFlattenTagged
#print axioms wordsLength
#print axioms wordsExactNodup
#print axioms wordsThroughNodup
#print axioms tupleChoicesNodup
end U07ActualRegionEnumerationCore
