import ActualOldActualWickSignedCharge432
import ActualOldSelectedAssignmentTotalParity432

/-! Exact actual generated selected record path signed grade.
Same true numbered d, full matched open/paired labels and
actual canonical output word. The literal physical O/C
path-type eligibility is an explicit source receipt, not
a claim from the total matrix's same-type cancellations.
Source-only. -/
namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickRecordDecoration851 ActualRecordPathAssignments851
  ActualSignedWickAssignmentRead851 ActualExteriorCoefficientRead851
  ActualOrderedPathProduct851
open scoped BigOperators
noncomputable section
variable {n:ℕ}{Out:Type}[LinearOrder Out][Fintype Out]
variable {O:Fin n→Type}{P:(i:Fin n)→Fin n→Type}

theorem actualOldFilterMapCharge432(ch:Out→ZMod 4)(input:Fin n→ZMod 4)
    (target:∀i,O i→Out)(d:∀i,SlotChoice (O:=O)(P:=P) i)
    (hOpen:∀i o,actualAssignedTarget target i (d i)=some o→ch o=input i)
    (w:List (Fin n)):
    ((w.filterMap (fun i=>actualAssignedTarget target i (d i))).map ch).sum=
      ((w.filter (fun i=>(actualAssignedTarget target i (d i)).isSome)).map input).sum:=by
  induction w with
  | nil=>rfl
  | cons i w ih=>
    cases h:actualAssignedTarget target i (d i) with
    | none=>simp [h,ih]
    | some o=>simp [h,ih,hOpen i o h]

theorem actualOldMatchedOpenCharge432(ch:Out→ZMod 4)(input:Fin n→ZMod 4)
    (t:WickRecord (Fin n))(ht:t∈actualOrderedRecordRoster n)
    (d:∀i,SlotChoice (O:=O)(P:=P) i)(hm:generatedMatch t d)
    (target:∀i,O i→Out)
    (hOpen:∀i o,actualAssignedTarget target i (d i)=some o→ch o=input i):
    (((List.finRange n).filterMap (fun i=>actualAssignedTarget target i (d i))).map ch).sum=
      (t.opens.map input).sum:=by
  classical
  rw [actualOldFilterMapCharge432 ch input target d hOpen]
  let L:=(List.finRange n).filter (fun i=>(actualAssignedTarget target i (d i)).isSome)
  have hL:L.Nodup:=(List.nodup_finRange n).filter _
  have ht':t∈actualWickRecords (List.finRange n):=by simpa [actualOrderedRecordRoster] using ht
  have hN:=actualRecordNodup _ (List.nodup_finRange n) t ht'
  have hO:t.opens.Nodup:=(List.nodup_append.mp hN).1
  have hp:L.Perm t.opens:=List.Perm.of_nodup_nodup_toFinset_eq hL hO (by
    ext i
    simp [L,List.mem_filter,actualOldMatchedOpenMembership432 t ht d hm target i])
  exact (hp.map input).sum_eq

theorem actualOldSelectedRecordPathSignedCharge432(ch:Out→ZMod 4)(input:Fin n→ZMod 4)
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)
    (out:Finset Out)(t:WickRecord (Fin n))(ht:t∈actualOrderedRecordRoster n)
    (d:∀i,SlotChoice (O:=O)(P:=P) i)
    (hOpen:∀i o,actualAssignedTarget target i (d i)=some o→ch o=input i)
    (hPair:∀p∈t.pairs,input p.1+input p.2=0)
    (hn:actualRecordPathRead a c target h out t d≠0):
    ∑o∈out,ch o=((List.finRange n).map input).sum:=by
  classical
  have hm:generatedMatch t d:=by
    by_contra hbad
    exact hn (actualRecordPathMismatchZero a c target h out t d hbad)
  have hm0:=hm
  unfold actualRecordPathRead markedSlotValue at hn
  unfold generatedMatch at hm0
  simp only [hm0,if_true] at hn
  rw [actualOrderedProductFinRange,actualAssignedKernelProduct,smul_smul] at hn
  let w:List Out:=(List.finRange n).filterMap (fun i=>actualAssignedTarget target i (d i))
  have hw:actualOutputCoefficient out (openProduct (signedBasis Out) w)≠0:=by
    intro hz
    exact hn (by simp [w,hz,map_smul])
  have hBasis:∀i j,(signedBasis Out i) j≠0→ch j=ch i:=by
    intro i j hj
    have he:j=i:=by
      by_contra hh
      exact hj (by simp [signedBasis,Finsupp.single_apply,hh,Ne.symm hh])
    simp [he]
  have ho:=actualOldOpenWordCharge432 ch ch (signedBasis Out) hBasis w out hw
  have hOpenCharge:=actualOldMatchedOpenCharge432 ch input t ht d hm target hOpen
  have ht':t∈actualWickRecords (List.finRange n):=by simpa [actualOrderedRecordRoster] using ht
  have hp:=actualWickRecordSlots (List.finRange n) t ht'
  have he:(t.opens.map input).sum=((List.finRange n).map input).sum:=by
    have hh:= (hp.map input).sum_eq
    simpa [recordSlots,actualOldPairEndpointChargeZero432 input t.pairs hPair] using hh
  exact ho.trans (hOpenCharge.trans he)

end
end XuGap.ActualWickGeneratedBase851
