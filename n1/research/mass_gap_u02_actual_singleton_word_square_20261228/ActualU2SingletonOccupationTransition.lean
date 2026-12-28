import XuGap.ActualU2OccupiedWordMinorRead
namespace XuGap.ActualU2SingletonOccupationTransition
noncomputable section
open scoped BigOperators
open ActualU2PairParticleHole ActualU2OccupationWordTransition
variable {p:ℕ}
def referenceLines (plus:Fin p→Bool):Finset (PairSlot p):=Finset.univ.filter (fun i=>plus i.1=true)
def singletonResult (plus:Fin p→Bool) (V:List (PairSlot p)) (S:Finset (PairSlot p)):Finset (PairSlot p):=
  Finset.univ.filter (fun i=>if i.1∈V.map Prod.fst then plus i.1=true else i∈S)
theorem singletonResult_mem (plus:Fin p→Bool) (V:List (PairSlot p)) (S:Finset (PairSlot p)) (i:PairSlot p):
    i∈singletonResult plus V S ↔ if i.1∈V.map Prod.fst then plus i.1=true else i∈S := by simp [singletonResult]
theorem pairSlot_eq_or_partner (i j:PairSlot p) (h:i.1=j.1):j=i∨j=partner i := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  change a=c at h
  subst c
  fin_cases b <;> fin_cases d <;> simp [partner]
theorem singleton_transition_exact (plus:Fin p→Bool) (V:List (PairSlot p)) (S:Finset (PairSlot p))
    (hn:(V.map Prod.fst).Nodup) (h:∀ i∈V,i∈S ∧ partner i∉S):
    occupationTransition plus V S=some (singletonResult plus V S) := by
  induction V with
  | nil =>
    simp [occupationTransition]
    ext i
    simp [singletonResult]
  | cons i V ih =>
    have hn1:(V.map Prod.fst).Nodup:=(List.nodup_cons.mp hn).2
    have hn0:i.1∉V.map Prod.fst:=(List.nodup_cons.mp hn).1
    have htail:=ih hn1 (fun j hj=>h j (List.mem_cons_of_mem _ hj))
    let T:=singletonResult plus V S
    have hi:i∈T := (singletonResult_mem plus V S i).mpr (by simp [hn0,(h i List.mem_cons_self).1])
    have hpi:partner i∉T := by
      intro he
      have hm:=(singletonResult_mem plus V S (partner i)).mp he
      simp [partner,hn0] at hm
      exact (h i List.mem_cons_self).2 hm
    have ha:occupationAllowed plus i T := by
      unfold occupationAllowed
      split_ifs
      · exact hpi
      · exact hi
    rw [occupationTransition,htail]
    change (if occupationAllowed plus i T then some (occupationFlip plus i T) else none)=_
    rw [if_pos ha]
    congr 1
    ext j
    rw [singletonResult_mem]
    by_cases hj:j.1=i.1
    · have hjj:=pairSlot_eq_or_partner i j hj.symm
      rcases hjj with rfl|rfl
      · by_cases hp:plus j.1=true <;> simp [occupationFlip,hp,hi,hpi]
      · by_cases hp:plus i.1=true <;> simp [occupationFlip,hp,hi,hpi,show (partner i).1=i.1 from rfl]
    · have hji:j≠i:=fun he=>hj (congrArg Prod.fst he)
      have hjp:j≠partner i:=by
        intro he
        apply hj
        rw [he]
        rfl
      by_cases hp:plus i.1=true <;> simp [occupationFlip,hp,hji,hjp,hj,T,singletonResult_mem]
#print axioms singletonResult_mem
#print axioms pairSlot_eq_or_partner
#print axioms singleton_transition_exact
end
end XuGap.ActualU2SingletonOccupationTransition
