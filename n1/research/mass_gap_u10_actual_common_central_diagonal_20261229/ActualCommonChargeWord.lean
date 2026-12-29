import XuGap.ActualCommonGroundCharge
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (Q:Module.End ℂ S.resolution.smooth)
  (hLocal:∀ A:ActualGroundAtom F,∃ q:List (ActualGroundAtom F)→₀ℂ,
    ∀ v:S.resolution.smooth,
    Q (A.field.val.act v)=
      q.sum (fun l c=>c•actualGroundAtomAct l v)+
      (if A.par then -(A.field.val.act (Q v)) else A.field.val.act (Q v)))

include hLocal in
theorem actualCommonCharge_word (l:List (ActualGroundAtom F)):
    ∃ q:List (ActualGroundAtom F)→₀ℂ,
      ∀ v:S.resolution.smooth, Q v=0→
       Q (actualGroundAtomAct l v)= q.sum (fun m c=>c•actualGroundAtomAct m v):=by
  classical
  induction l with
  | nil=>exact ⟨0,fun v hv=>by simpa using hv⟩
  | cons A l ih=>
    obtain ⟨p,hp⟩:=hLocal A
    obtain ⟨q,hq⟩:=ih
    let r:List (ActualGroundAtom F)→₀ℂ:= p.sum (fun m c=>Finsupp.single (m++l) c)
    let t:List (ActualGroundAtom F)→₀ℂ:= q.sum (fun m c=>Finsupp.single (A::m) c)
    refine ⟨r+(if A.par then -t else t),?_⟩
    intro v hv
    let B:=Finsupp.linearCombination ℂ (fun m:List (ActualGroundAtom F)=>actualGroundAtomAct m v)
    change _=B (r+(if A.par then -t else t))
    simp only [actualGroundAtomAct_cons,Module.End.mul_apply,hp,hq _ hv,map_add]
    have hR : B r=p.sum (fun m c=>c•actualGroundAtomAct m (actualGroundAtomAct l v)):=by
      unfold r
      simp only [Finsupp.sum,map_sum]
      apply Finset.sum_congr rfl
      intro m _
      change (Finsupp.linearCombination ℂ _) (Finsupp.single (m++l) (p m))=_
      rw [Finsupp.linearCombination_single,actualGroundAtomAct_append,Module.End.mul_apply]
    have hT : B t=A.field.val.act (q.sum (fun m c=>c•actualGroundAtomAct m v)):=by
      unfold t
      simp only [Finsupp.sum,map_sum,map_smul]
      apply Finset.sum_congr rfl
      intro m _
      change (Finsupp.linearCombination ℂ _) (Finsupp.single (A::m) (q m))=_
      rw [Finsupp.linearCombination_single,actualGroundAtomAct_cons,Module.End.mul_apply]
    rw [hR]
    cases hp:A.par <;> simp [hT]

#print axioms XuGap.actualCommonCharge_word
end XuGap
