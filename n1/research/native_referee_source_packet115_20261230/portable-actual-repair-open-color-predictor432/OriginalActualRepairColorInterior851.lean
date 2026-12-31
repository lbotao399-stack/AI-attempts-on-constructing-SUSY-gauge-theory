import OriginalActualRepairColorGapList851
import OriginalActualRepairColorLeading851
import Mathlib.Tactic

/-! Direct positional two-sided four-color insertion recurrence.
The two deleted endpoint colors each subtract the literal B(xy)
and deletion of the freely summed middle color restores twice
that value. All actual forbidden-color corrections explicit. -/
namespace XuGap.ActualRepairColorWord851
open scoped BigOperators
noncomputable section

def gapSum (x y:List Color):ℕ:=∑ b:Color,B (x++b::y)

def allowed (a c:Color):Finset Color:=(Finset.univ.erase a).erase c

theorem sumEraseZero (s:Finset Color)(a:Color)(f:Color→ℕ)(hf:f a=0):
    ∑ b∈s.erase a,f b=∑ b∈s,f b:=by
  by_cases ha:a∈s
  · have h:=Finset.sum_erase_add (s := s) (f := f) ha
    simpa [hf] using h
  · rw [Finset.erase_eq_of_notMem ha]

theorem allowedComm (a c:Color):allowed a c=allowed c a:=by
  ext b
  simp [allowed,and_comm]

theorem leftDup (x y:List Color)(a:Color):B ((x++[a])++a::y)=0:=by
  rw [List.append_assoc]
  exact duplicateBoundaryLeft x y a

theorem rightDup (x y:List Color)(c:Color):B (x++c::c::y)=0:=
  duplicateBoundaryLeft x y c

theorem gapExclude (x y:List Color)(a c:Color):
    (∑ b∈allowed a c,B ((x++[a])++b::c::y))=gapSum (x++[a]) (c::y):=by
  unfold allowed gapSum
  rw [sumEraseZero _ c _ (rightDup (x++[a]) y c),
      sumEraseZero _ a _ (leftDup x (c::y) a)]

theorem leftEndpointCorrection (x y:List Color)(a c:Color):
    (∑ b∈allowed a c,B (x++b::c::y))+B ((x++[a])++c::y)=gapSum x (c::y):=by
  unfold allowed gapSum
  rw [sumEraseZero _ c _ (rightDup x y c)]
  have h:=Finset.sum_erase_add (s := Finset.univ) (f := fun b:Color=>B (x++b::c::y)) (Finset.mem_univ a)
  simpa [List.append_assoc] using h

theorem rightEndpointCorrection (x y:List Color)(a c:Color):
    (∑ b∈allowed a c,B ((x++[a])++b::y))+B ((x++[a])++c::y)=gapSum (x++[a]) y:=by
  rw [allowedComm]
  unfold allowed gapSum
  rw [sumEraseZero _ a _ (leftDup x y a)]
  exact Finset.sum_erase_add (s := Finset.univ) (f := fun b:Color=>B ((x++[a])++b::y)) (Finset.mem_univ c)

theorem actualMiddleCount (x y:List Color)(a c:Color):
    (allowed a c).card*B ((x++[a])++c::y)=2*B ((x++[a])++c::y):=by
  by_cases h:a=c
  · subst c
    rw [leftDup,mul_zero,mul_zero]
  · have hc:c∈Finset.univ.erase a:=by simp [Ne.symm h]
    have hs:(Finset.univ.erase a).card=3:=by simp
    unfold allowed
    rw [Finset.card_erase_of_mem hc,hs]

theorem actualGapDeletionSplit (x y:List Color)(b:Color)(h:Proper (x++b::y)):
    B (x++b::y)=
       ((deletions x).map (fun z=>B (z++b::y))).sum+B (x++y)+
       ((deletions y).map (fun z=>B (x++b::z))).sum:=by
  have hn:x++b::y≠[]:=by simp
  rw [BwholeRec _ hn h,deletionsAppend]
  simp [deletions,List.map_append,List.map_map,Function.comp_def,add_assoc,add_left_comm,add_comm]

theorem interiorDeletion (x y:List Color)(a c:Color)
    (hx:Proper (x++[a]))(hy:Proper (c::y)):
    gapSum (x++[a]) (c::y)=
      ((deletions (x++[a])).map (fun z=>gapSum z (c::y))).sum+
      ((deletions (c::y)).map (fun z=>gapSum (x++[a]) z)).sum:=by
  classical
  let L:=x++[a]
  let R:=c::y
  let S:=allowed a c
  have hbody (b:Color)(hb:b∈S):B (L++b::R)=
      ((deletions L).map (fun z=>B (z++b::R))).sum+B (L++R)+
      ((deletions R).map (fun z=>B (L++b::z))).sum:=by
    have hbc:b≠c:=(Finset.mem_erase.mp hb).1
    have hba:b≠a:=(Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
    apply actualGapDeletionSplit
    exact (properInteriorGap x y a b c).2 ⟨hx,hy,hba.symm,hbc⟩
  have hRead:gapSum L R=∑ b∈S,B (L++b::R):=(gapExclude x y a c).symm
  have hsum:gapSum L R=
      ((deletions L).map (fun z=>∑ b∈S,B (z++b::R))).sum+
      S.card*B (L++R)+
      ((deletions R).map (fun z=>∑ b∈S,B (L++b::z))).sum:=by
    rw [hRead,Finset.sum_congr rfl hbody,Finset.sum_add_distrib,Finset.sum_add_distrib,
      listFinsetSumComm,listFinsetSumComm,Finset.sum_const,nsmul_eq_mul]
    rfl
  have hleft:((deletions L).map (fun z=>∑ b∈S,B (z++b::R))).sum+B (L++R)=
      ((deletions L).map (fun z=>gapSum z R)).sum:=by
    dsimp [L,R,S]
    rw [deletionsLast]
    simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,List.map_singleton,List.sum_cons,List.sum_nil,add_zero]
    simp_rw [gapExclude]
    have h:=leftEndpointCorrection x y a c
    omega
  have hright:((deletions R).map (fun z=>∑ b∈S,B (L++b::z))).sum+B (L++R)=
      ((deletions R).map (fun z=>gapSum L z)).sum:=by
    dsimp [L,R,S]
    simp only [deletions,List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
    simp_rw [gapExclude]
    have h:=rightEndpointCorrection x y a c
    omega
  have hm:S.card*B (L++R)=2*B (L++R):=actualMiddleCount x y a c
  rw [hm] at hsum
  change gapSum L R=((deletions L).map (fun z=>gapSum z R)).sum+((deletions R).map (fun z=>gapSum L z)).sum
  omega

end
end XuGap.ActualRepairColorWord851
#print axioms XuGap.ActualRepairColorWord851.leftEndpointCorrection
#print axioms XuGap.ActualRepairColorWord851.rightEndpointCorrection
#print axioms XuGap.ActualRepairColorWord851.actualMiddleCount
#print axioms XuGap.ActualRepairColorWord851.interiorDeletion
