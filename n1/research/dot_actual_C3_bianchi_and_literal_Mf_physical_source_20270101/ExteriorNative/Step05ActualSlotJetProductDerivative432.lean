import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Sort

/-! Exact ordered derivative strike for a finite set of numbered
scalar factors, same list-of-marks HasDerivAt interface as original
held mixed Bell/ratio jet. No division by a zero factor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {I M:Type*}[Fintype I][DecidableEq I]
variable (F:I→List M→ℝ→ℂ)

def actualSlotJetProduct432 (alloc:I→List M)(t:ℝ):ℂ:=
  ∏i,F i (alloc i) t

def actualSlotJetStrike432 (alloc:I→List M)(a:M)(i:I):I→List M:=
  Function.update alloc i (a::alloc i)

theorem actualSlotJetStrikeProduct432 (alloc:I→List M)(a:M)(i:I)(t:ℝ):
    actualSlotJetProduct432 F (actualSlotJetStrike432 alloc a i) t=
      (∏j∈(Finset.univ:Finset I).erase i,F j (alloc j) t) * F i (a::alloc i) t:=by
  classical
  unfold actualSlotJetProduct432 actualSlotJetStrike432
  rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem actualSlotJetProductDerivative432 (alloc:I→List M)(a:M)(s:ℝ)
    (hF:∀i p,HasDerivAt (F i p) (F i (a::p) s) s):
    HasDerivAt (actualSlotJetProduct432 F alloc)
      (∑i,actualSlotJetProduct432 F (actualSlotJetStrike432 alloc a i) s) s:=by
  classical
  have h:=HasDerivAt.finsetProd (u:=Finset.univ)
    (fun i _=>hF i (alloc i))
  have he:(∑i,actualSlotJetProduct432 F (actualSlotJetStrike432 alloc a i) s)=
      ∑i,(∏j∈(Finset.univ:Finset I).erase i,F j (alloc j) s) • F i (a::alloc i) s:=by
    simp only [actualSlotJetStrikeProduct432,smul_eq_mul]
  have hf:actualSlotJetProduct432 F alloc=∏i,F i (alloc i):=by
    funext t
    simp [actualSlotJetProduct432,Finset.prod_apply]
  rw [he,hf]
  exact h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualSlotJetProductDerivative432


namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {I M:Type*}[Fintype I][DecidableEq I]
variable (F:I→List M→ℝ→ℂ)

def actualOrderedSlotAllocations432 :List M→List (I→List M)
  | []=>[fun _=>[]]
  | a::l=>(actualOrderedSlotAllocations432 l).flatMap
      (fun alloc=>((Finset.univ:Finset I).toList.map (actualSlotJetStrike432 alloc a)))

def actualOrderedSlotProductJet432 (l:List M)(t:ℝ):ℂ:=
  ((actualOrderedSlotAllocations432 (I:=I) l).map (fun alloc=>actualSlotJetProduct432 F alloc t)).sum

theorem actualOrderedListSumDerivative432 {A:Type*}
    (l:List A)(f:A→ℝ→ℂ)(g:A→ℂ)(s:ℝ)
    (hf:∀a∈l,HasDerivAt (f a) (g a) s):
    HasDerivAt (fun t=>(l.map fun a=>f a t).sum) ((l.map g).sum) s:=by
  induction l with
  | nil=>simpa using hasDerivAt_const s (0:ℂ)
  | cons a l ih=>
    simpa only [List.map_cons,List.sum_cons] using
      HasDerivAt.fun_add (hf a (by simp)) (ih (fun b hb=>hf b (by simp [hb])))

theorem actualOrderedSlotProductJetStep432 (a:M)(s:ℝ)(l:List M)
    (hF:∀i p,HasDerivAt (F i p) (F i (a::p) s) s):
    HasDerivAt (actualOrderedSlotProductJet432 F l)
      (actualOrderedSlotProductJet432 F (a::l) s) s:=by
  classical
  have h:=actualOrderedListSumDerivative432 (actualOrderedSlotAllocations432 (I:=I) l)
    (actualSlotJetProduct432 F)
    (fun alloc=>∑i,actualSlotJetProduct432 F (actualSlotJetStrike432 alloc a i) s) s
    (fun alloc _=>actualSlotJetProductDerivative432 F alloc a s hF)
  have he:actualOrderedSlotProductJet432 F (a::l) s=
      ((actualOrderedSlotAllocations432 (I:=I) l).map
        (fun alloc=>∑i,actualSlotJetProduct432 F (actualSlotJetStrike432 alloc a i) s)).sum:=by
    change (((actualOrderedSlotAllocations432 (I:=I) l).flatMap
      (fun alloc=>((Finset.univ:Finset I).toList.map (actualSlotJetStrike432 alloc a)))).map
      (fun alloc=>actualSlotJetProduct432 F alloc s)).sum=_
    generalize actualOrderedSlotAllocations432 (I:=I) l=xs
    induction xs with
    | nil=>rfl
    | cons alloc xs ih=>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
        List.map_map,Function.comp_def,ih]
      congr 1
      rw [←List.sum_toFinset _ (Finset.nodup_toList _)]
      simp
  rw [he]
  exact h

theorem actualOrderedSlotProductJetEmpty432 (s:ℝ):
    actualOrderedSlotProductJet432 F [] s=∏i,F i [] s:=by
  simp [actualOrderedSlotProductJet432,actualOrderedSlotAllocations432,actualSlotJetProduct432]

theorem actualOrderedSlotAllocationsLength432 (l:List M):
    (actualOrderedSlotAllocations432 (I:=I) l).length=(Fintype.card I)^l.length:=by
  induction l with
  | nil=>simp [actualOrderedSlotAllocations432]
  | cons a l ih=>
    simp [actualOrderedSlotAllocations432,List.length_flatMap,List.map_ofFn,
      ih,pow_succ,Nat.mul_comm]

theorem actualSlotJetStrikeCount432 (alloc:I→List M)(a:M)(i:I):
    (∑j,(actualSlotJetStrike432 alloc a i j).length)=
      (∑j,(alloc j).length)+1:=by
  classical
  unfold actualSlotJetStrike432
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ←Finset.sum_erase_add (Finset.univ:Finset I) _ (Finset.mem_univ i),Function.update_self]
  have he:(∑j∈(Finset.univ:Finset I).erase i,(Function.update alloc i (a::alloc i) j).length)=
      ∑j∈(Finset.univ:Finset I).erase i,(alloc j).length:=by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he]
  simp [Nat.add_assoc]

theorem actualOrderedSlotAllocationCount432 (l:List M):
    ∀alloc∈actualOrderedSlotAllocations432 (I:=I) l,(∑i,(alloc i).length)=l.length:=by
  induction l with
  | nil=>
    intro alloc ha
    have he:alloc=(fun _=>[]:I→List M):=by simpa [actualOrderedSlotAllocations432] using ha
    subst alloc
    simp
  | cons a l ih=>
    intro alloc ha
    rw [actualOrderedSlotAllocations432] at ha
    obtain ⟨p,hp,ha'⟩:=List.mem_flatMap.mp ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha'
    rw [actualSlotJetStrikeCount432,ih p hp]
    rfl

theorem actualOrderedSlotAllocationStruckCount432 (l:List M)(alloc:I→List M)
    (ha:alloc∈actualOrderedSlotAllocations432 (I:=I) l):
    ((Finset.univ:Finset I).filter (fun i=>alloc i≠[])).card≤l.length:=by
  classical
  rw [←actualOrderedSlotAllocationCount432 l alloc ha]
  calc
    _=∑i∈(Finset.univ:Finset I).filter (fun i=>alloc i≠[]),1:=by simp
    _≤∑i∈(Finset.univ:Finset I).filter (fun i=>alloc i≠[]),(alloc i).length:=by
      apply Finset.sum_le_sum
      intro i hi
      exact Nat.one_le_iff_ne_zero.mpr (fun hz=>(Finset.mem_filter.mp hi).2
        (List.length_eq_zero_iff.mp hz))
    _≤_:=Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrderedSlotProductJetStep432
#print axioms Step17Source.Occupied.Marked.actualOrderedSlotAllocationStruckCount432

