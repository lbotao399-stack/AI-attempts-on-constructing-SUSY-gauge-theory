import ActualPortCenteredContactMap432
import ActualPortTargetRawPastWord432
/-! Exact whole contact map does not introduce a new physical
gluino coordinate. Every surviving or contracted occurrence came
from the actual same word. Thus physical half-support is preserved
without assuming separate local multiplicativity. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 700000
variable {n:Type*}

theorem actualPortCenteredSplitSupport432(a b:ℂ)(l:List n)
    (t:ActualPortCenteredSplitTerm432 n)(ht:t∈actualPortCenteredSplitExpand432 a b l):
    (∀i∈t.l,i∈l)∧(∀i∈t.r,i∈l):=by
  induction l generalizing t with
  | nil=>
    simp only [actualPortCenteredSplitExpand432,List.mem_singleton] at ht
    subst t
    simp
  | cons i l ih=>
    simp only [actualPortCenteredSplitExpand432,List.mem_append,List.mem_map] at ht
    rcases ht with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · obtain ⟨hl,hr⟩:=ih v hv
      constructor
      · intro j hj
        simp only [actualPortCenteredSplitL432,List.mem_cons] at hj
        rcases hj with rfl|hj
        · simp
        · exact List.mem_cons_of_mem i (hl j hj)
      · intro j hj
        exact List.mem_cons_of_mem i (hr j hj)
    · obtain ⟨hl,hr⟩:=ih v hv
      constructor
      · intro j hj
        exact List.mem_cons_of_mem i (hl j hj)
      · intro j hj
        simp only [actualPortCenteredSplitR432,List.mem_cons] at hj
        rcases hj with rfl|hj
        · simp
        · exact List.mem_cons_of_mem i (hr j hj)

variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]

theorem actualPortCenteredRawPastWordMem432(l:List (Tx N (Fin 3)))
    (hl:∀i∈l,(i.1 3).valMinAbs<0):
    actualPortGrassWord432 l∈actualPortTargetPastGrass432 N:=by
  let A:=actualPortTargetPastGrass432 N
  induction l with
  | nil=>exact A.one_mem
  | cons i l ih=>
    change actualPortGrassGen432 i*actualPortGrassWord432 l∈A
    exact A.mul_mem (actualPortTargetRawPastGenerator432 i.1 (hl i (by simp)) i.2.1 i.2.2)
      (ih fun j hj=>hl j (by simp [hj]))

theorem actualPortCenteredContactPastSupport432(B:Op (Tx N (Fin 3)))(a b:ℂ)
    (l:List (Tx N (Fin 3)))(hl:∀i∈l,(i.1 3).valMinAbs<0):
    actualPortCenteredContactMap432 B a b l∈actualPortTargetPastGrass432 N:=by
  let A:=actualPortTargetPastGrass432 N
  unfold actualPortCenteredContactMap432
  have hterm:∀t∈actualPortCenteredSplitExpand432 a b l,
      actualPortCenteredContactTerm432 B t∈A:=by
    intro t ht
    apply A.smul_mem
    exact actualPortCenteredRawPastWordMem432 t.l
      (fun i hi=>hl i ((actualPortCenteredSplitSupport432 a b l t ht).1 i hi))
  have hsum:∀ts:List (ActualPortCenteredSplitTerm432 (Tx N (Fin 3))),
      (∀t∈ts,actualPortCenteredContactTerm432 B t∈A)→
      ((ts.map (actualPortCenteredContactTerm432 B)).sum)∈A:=by
    intro ts hs
    induction ts with
    | nil=>exact A.zero_mem
    | cons t ts ih=>
      simp only [List.map_cons,List.sum_cons]
      exact A.add_mem (hs t (by simp)) (ih (fun x hx=>hs x (by simp [hx])))
  exact hsum _ hterm
end
end Paper
#print axioms Paper.actualPortCenteredSplitSupport432
#print axioms Paper.actualPortCenteredRawPastWordMem432
#print axioms Paper.actualPortCenteredContactPastSupport432
