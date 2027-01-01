import ActualPortMarkedSubsetDegree432
/-! Literal ordered source substitution. Lower indices retain sigma;
upper indices split into shifted sigma and lambda. The all-lambda
upper branch is a single distinguished term; multiplicities are retained. -/
namespace Paper
open YM YM.CF Finset Matrix
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 800000

def actualPortGrassWord432 {m:Type*}[Fintype m][LinearOrder m](l:List m):actualPortGrass432 m :=
  (l.map actualPortGrassGen432).prod

def actualPortShiftSource432(s:Finset n)(i:n):actualPortGrass432 (n⊕n):=
  if i∈s then actualPortGrassGen432 (Sum.inl i) else actualPortGrassGen432 (Sum.inl i)+actualPortGrassGen432 (Sum.inr i)

def actualPortShiftExpand432(s:Finset n):List n→List (List (n⊕n))
  | [] => [[]]
  | i::l => if i∈s then (actualPortShiftExpand432 s l).map (fun t=>Sum.inl i::t)
            else (actualPortShiftExpand432 s l).map (fun t=>Sum.inl i::t) ++
                 (actualPortShiftExpand432 s l).map (fun t=>Sum.inr i::t)

def actualPortShiftMain432(s:Finset n)(l:List n):List (n⊕n):=
  l.map fun i=>if i∈s then Sum.inl i else Sum.inr i

theorem actualPortListMulMapSum432{ι R:Type*}[Semiring R](a:R)(f:ι→R)(l:List ι):
    (l.map fun t=>a*f t).sum=a*(l.map f).sum:=by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih,mul_add]

theorem actualPortShiftExpandSum432(s:Finset n)(l:List n):
    ((actualPortShiftExpand432 s l).map actualPortGrassWord432).sum=(l.map (actualPortShiftSource432 s)).prod:=by
  induction l with
  | nil => simp [actualPortShiftExpand432,actualPortGrassWord432]
  | cons i l ih =>
    by_cases hi:i∈s
    · simp only [actualPortShiftExpand432,if_pos hi,List.map_map,Function.comp_def,actualPortShiftSource432,List.map_cons,List.prod_cons]
      change ((actualPortShiftExpand432 s l).map (fun t=>actualPortGrassGen432 (Sum.inl i)*actualPortGrassWord432 t)).sum=_
      rw [actualPortListMulMapSum432,ih]
    · simp only [actualPortShiftExpand432,if_neg hi,List.map_append,List.sum_append,List.map_map,Function.comp_def,actualPortShiftSource432,List.map_cons,List.prod_cons]
      change ((actualPortShiftExpand432 s l).map (fun t=>actualPortGrassGen432 (Sum.inl i)*actualPortGrassWord432 t)).sum+
        ((actualPortShiftExpand432 s l).map (fun t=>actualPortGrassGen432 (Sum.inr i)*actualPortGrassWord432 t)).sum=_
      rw [actualPortListMulMapSum432,actualPortListMulMapSum432,ih,←add_mul]

theorem actualPortGrassWordSubsetDegree432{m:Type*}[Fintype m][LinearOrder m](S:Finset m)(l:List m):
    actualPortSubsetDegree432 S ((l.filter fun i=>i∈S).length) (actualPortGrassWord432 l):=by
  induction l with
  | nil => exact actualPortSubsetDegreeOne432 S
  | cons i l ih =>
    have h:=actualPortSubsetDegreeMul432 S (actualPortSubsetDegreeGen432 S i) ih
    by_cases hi:i∈S
    · simpa [actualPortGrassWord432,hi,Nat.add_comm] using h
    · simpa [actualPortGrassWord432,hi] using h

-- The distinguished summand is selected by zero occurrences of retained upper sigma.
def actualPortRetainedUpper432(s:Finset n):n⊕n→Bool
  | Sum.inl i => decide (i∉s)
  | Sum.inr _ => false

theorem actualPortShiftUniqueMain432(s:Finset n)(l:List n):
    (actualPortShiftExpand432 s l).filter (fun t=>(t.filter (actualPortRetainedUpper432 s)).isEmpty)=[actualPortShiftMain432 s l]:=by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hi:i∈s
    · simp [actualPortShiftExpand432,hi,List.filter_map,Function.comp_def,
        actualPortRetainedUpper432,ih,actualPortShiftMain432]
    · simp [actualPortShiftExpand432,hi,List.filter_append,List.filter_map,Function.comp_def,
        actualPortRetainedUpper432,ih,actualPortShiftMain432]
def actualPortRetainedLower432(s:Finset n):n⊕n→Bool
  | Sum.inl i => decide (i∈s)
  | Sum.inr _ => false

def actualPortRetainedLambda432:n⊕n→Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

theorem actualPortShiftCount432(s:Finset n)(l:List n)(t:List (n⊕n))
    (ht:t∈actualPortShiftExpand432 s l):
    let a:=(l.filter fun i=>i∉s).length
    let b:=(l.filter fun i=>i∈s).length
    let m:=(t.filter (actualPortRetainedUpper432 s)).length
    m≤a ∧ (t.filter (actualPortRetainedLower432 s)).length=b ∧
      (t.filter (actualPortRetainedLambda432 (n:=n))).length=a-m:=by
  induction l generalizing t with
  | nil =>
    simp [actualPortShiftExpand432] at ht
    subst t
    simp
  | cons i l ih =>
    by_cases hi:i∈s
    · simp only [actualPortShiftExpand432,if_pos hi,List.mem_map] at ht
      obtain ⟨v,hv,rfl⟩:=ht
      obtain ⟨hm,hb,ha⟩:=ih v hv
      simp [actualPortRetainedUpper432,actualPortRetainedLower432,actualPortRetainedLambda432,hi,hm,hb,ha]
      exact (by simpa using hm)
    · simp only [actualPortShiftExpand432,if_neg hi,List.mem_append,List.mem_map] at ht
      rcases ht with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
      · obtain ⟨hm,hb,ha⟩:=ih v hv
        simp [actualPortRetainedUpper432,actualPortRetainedLower432,actualPortRetainedLambda432,hi,hm,hb,ha]
        exact (by simpa using hm)
      · obtain ⟨hm,hb,ha⟩:=ih v hv
        simp only [actualPortRetainedUpper432,actualPortRetainedLower432,actualPortRetainedLambda432,hi,
          not_false_eq_true,decide_true,decide_false,List.filter_cons,if_true,Bool.false_eq_true,if_false,List.length_cons]
        omega
end
end Paper
#print axioms Paper.actualPortShiftExpandSum432
#print axioms Paper.actualPortGrassWordSubsetDegree432
#print axioms Paper.actualPortShiftUniqueMain432

#print axioms Paper.actualPortShiftCount432
