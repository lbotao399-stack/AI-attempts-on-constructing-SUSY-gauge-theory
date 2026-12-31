import OriginalActualRepairCyclicColor851
import Mathlib.Tactic

/-! Direct full second Eq(118.3). One free cyclic letter is removed,
giving the open deletion weight with the native two-letter base 6.
Forbidden endpoint colors are restored by the same cyclic word
by rotation, without a presumed uniform proper-color marginal. -/
namespace XuGap.ActualRepairColorWord851
open scoped BigOperators
noncomputable section

def cycSum (x:List Color):ℕ:=∑ b:Color,C (b::x)

theorem cycExclude (x:List Color)(a c:Color):
    (∑ b∈allowed c a,C (b::c::(x++[a])))=cycSum (c::(x++[a])):=by
  unfold allowed cycSum
  rw [sumEraseZero _ a _ (CduplicateSeam a (c::x)),
      sumEraseZero _ c _ (CduplicateHead c (x++[a]))]

theorem cycLeftCorrection (x:List Color)(a c:Color):
    (∑ b∈allowed c a,C (b::(x++[a])))+C (c::(x++[a]))=cycSum (x++[a]):=by
  unfold allowed cycSum
  rw [sumEraseZero _ a _ (CduplicateSeam a x)]
  exact Finset.sum_erase_add (s := Finset.univ) (f := fun b:Color=>C (b::(x++[a]))) (Finset.mem_univ c)

theorem cycRightCorrection (x:List Color)(a c:Color):
    (∑ b∈allowed c a,C (b::c::x))+C (c::(x++[a]))=cycSum (c::x):=by
  rw [allowedComm]
  unfold allowed cycSum
  have hr:C (a::c::x)=C (c::(x++[a])):=Crotate a (c::x)
  rw [sumEraseZero _ c _ (CduplicateHead c x),←hr]
  exact Finset.sum_erase_add (s := Finset.univ) (f := fun b:Color=>C (b::c::x)) (Finset.mem_univ a)

theorem cycAllowedProper (x:List Color)(a c b:Color)(hx:Proper (c::(x++[a])))
    (hb:b∈allowed c a):CProper (b::c::(x++[a])):=by
  have hba:b≠a:=(Finset.mem_erase.mp hb).1
  have hbc:b≠c:=(Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
  change Proper (b::c::((x++[a])++[b]))
  rw [proper_cons_cons]
  refine ⟨hbc,?_⟩
  have h:Proper (((c::x)++[a])++b::[] )↔
    Proper ((c::x)++[a]) ∧ Proper [b] ∧ a≠b:=properGapCons (c::x) [] a b
  exact h.mpr ⟨hx,by simp [Proper],hba.symm⟩

theorem cycMiddleCount (x:List Color)(a c:Color):
    (allowed c a).card*C (c::(x++[a]))=2*C (c::(x++[a])):=by
  by_cases h:a=c
  · subst a
    rw [CduplicateSeam,mul_zero,mul_zero]
  · have ha:a∈Finset.univ.erase c:=by simp [h]
    have hs:(Finset.univ.erase c).card=3:=by simp
    unfold allowed
    rw [Finset.card_erase_of_mem ha,hs]

theorem cycRec (x:List Color)(a c:Color)(hx:Proper (c::(x++[a]))):
    cycSum (c::(x++[a]))=
      ((deletions (c::(x++[a]))).map cycSum).sum:=by
  let w:=c::(x++[a])
  let S:=allowed c a
  have hbody (b:Color)(hb:b∈S):C (b::w)=
    C w+((deletions w).map (fun z=>C (b::z))).sum:=by
    have hlen:2<(b::w).length:=by dsimp [w]; simp
    rw [CwholeRec _ hlen (cycAllowedProper x a c b hx hb)]
    simp [deletions,List.map_map,Function.comp_def]
  have hRead:cycSum w=∑b∈S,C (b::w):=(cycExclude x a c).symm
  have hsum:cycSum w=S.card*C w+
      ((deletions w).map (fun z=>∑b∈S,C (b::z))).sum:=by
    rw [hRead,Finset.sum_congr rfl hbody,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,listFinsetSumComm]
    rfl
  have hdel:deletions w=[x++[a]]++((deletions x).map (fun z=>c::(z++[a])))++[c::x]:=by
    dsimp [w]
    rw [deletions]
    simp [deletionsLast,List.map_append,List.map_map,Function.comp_def]
  have hM:S.card*C w=2*C w:=cycMiddleCount x a c
  rw [hM] at hsum
  have hleft:=cycLeftCorrection x a c
  have hright:=cycRightCorrection x a c
  change (∑ b∈S,C (b::(x++[a])))+C w=cycSum (x++[a]) at hleft
  change (∑ b∈S,C (b::c::x))+C w=cycSum (c::x) at hright
  change cycSum w=((deletions w).map cycSum).sum
  rw [hdel] at hsum ⊢
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,List.map_map,Function.comp_def,add_zero] at hsum ⊢
  have hi:((deletions x).map (fun z=>∑b∈S,C (b::c::(z++[a])))).sum=
      ((deletions x).map (fun z=>cycSum (c::(z++[a])))).sum:=by
    congr 1
    apply List.map_congr_left
    intro z _
    exact cycExclude z a c
  rw [hi] at hsum
  omega

theorem cycSumSingle (a:Color):cycSum [a]=6*B [a]:=by
  unfold cycSum
  rw [Bsingle]
  simp_rw [Cbase]
  rw [←Finset.sum_erase_add (s:=Finset.univ) (f:=fun b:Color=>if b≠a then 2 else 0) (Finset.mem_univ a)]
  have hsum:(∑b∈Finset.univ.erase a,(if b≠a then 2 else 0))=3*2:=by
    calc
      _=∑b∈Finset.univ.erase a,2:=by
        apply Finset.sum_congr rfl; intro b hb; rw [if_pos (Finset.mem_erase.mp hb).1]
      _=_:=by simp
  rw [hsum]
  simp

theorem actualCyclicGapDeletion (w:List Color)(hw:w≠[]):cycSum w=6*B w:=by
  induction hn:w.length using Nat.strong_induction_on generalizing w with
  | h n ih=>
    cases w with
    | nil=>contradiction
    | cons c x=>
      cases x with
      | nil=>exact cycSumSingle c
      | cons a y=>
        by_cases hp:Proper (c::a::y)
        · obtain ⟨z,d,he⟩:=existsLast (a::y) (by simp)
          rw [he] at hp ⊢
          rw [cycRec z d c hp,BwholeRec _ (by simp) hp,←List.sum_map_mul_left]
          congr 1
          apply List.map_congr_left
          intro v hv
          have hlen:=deletionLength (c::(z++[d])) v hv
          rw [he] at hn
          exact ih v.length (by omega) v (by intro he; subst v; simp at hlen) rfl
        · rw [Bbad _ hp,mul_zero]
          unfold cycSum
          apply Finset.sum_eq_zero
          intro b _
          exact CbadOpen _ (fun h=>hp (properTail b _ h))

end
end XuGap.ActualRepairColorWord851
#print axioms XuGap.ActualRepairColorWord851.cycLeftCorrection
#print axioms XuGap.ActualRepairColorWord851.cycRightCorrection
#print axioms XuGap.ActualRepairColorWord851.cycRec
#print axioms XuGap.ActualRepairColorWord851.actualCyclicGapDeletion
