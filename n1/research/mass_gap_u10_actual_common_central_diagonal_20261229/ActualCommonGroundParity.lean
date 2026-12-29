import XuGap.ActualCommonLorentzPointCentral
import XuGap.ActualGroundOddFromGraded
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}

theorem actualGroundAtomWord_grade (l:List (ActualGroundAtom F)) (v:S.resolution.smooth)
    (hv:F.grade.sign v=v):
    F.grade.sign (actualGroundAtomAct l v:H)=
      if actualGroundWordParity l then -(actualGroundAtomAct l v:H)
      else (actualGroundAtomAct l v:H):=by
  induction l with
  | nil=>simpa [actualGroundWordParity] using hv
  | cons A l ih=>
    let w:=actualGroundAtomAct l v
    have hh:=F.odd_even A.i A.f w
    change (A.field.val.act (F.grade.core w):H)=F.grade.output A.par (A.field.val.act w) at hh
    simp only [actualGroundAtomAct_cons,Module.End.mul_apply,actualGroundWordParity]
    change F.grade.sign (A.field.val.act w:H)=_
    have hCore:(F.grade.core w:H)=F.grade.sign w:=rfl
    cases hp:A.par <;> cases hl:actualGroundWordParity l <;>
      simp only [hp,hl,Bool.xor,if_true,if_false,Grading.output] at hh ih ⊢
    · have hw:F.grade.core w=w:=Subtype.ext (hCore.trans ih)
      rw [hw] at hh
      exact hh.symm
    · have hw:F.grade.core w= -w:=Subtype.ext (hCore.trans ih)
      rw [hw,map_neg,Submodule.coe_neg] at hh
      exact hh.symm
    · have hw:F.grade.core w=w:=Subtype.ext (hCore.trans ih)
      rw [hw,ContinuousLinearMap.neg_apply] at hh
      exact (neg_eq_iff_eq_neg.mp hh.symm)
    · have hw:F.grade.core w= -w:=Subtype.ext (hCore.trans ih)
      rw [hw,map_neg,Submodule.coe_neg,ContinuousLinearMap.neg_apply] at hh
      exact neg_injective hh.symm

variable (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hGrade:Commute F.grade.sign (S.cut 0))
  (hOddZero:∀ l:List (ActualGroundAtom F),actualGroundWordParity l=true→actualGroundAtomCorner l=0)

include hDense hGround hGrade hOddZero in
theorem actualCommonGround_even (v:H) (hv:S.cut 0 v=v):
    F.grade.sign v=v:=by
  let K:=Submodule.span ℂ (range (fun l:List (ActualGroundAtom F)=>actualGroundAtomCorner l F.vacuum))
  have hinc:(S.input 0).includeBand F.vacuum=F.vacuum:=Subtype.ext hGround
  have hK:↑K⊆{v:H|F.grade.sign v=v}:=by
    intro u hu
    change F.grade.sign u=u
    induction hu using Submodule.span_induction with
    | mem x hx=>
      obtain ⟨l,rfl⟩:=hx
      change F.grade.sign (actualGroundAtomCorner l F.vacuum)=actualGroundAtomCorner l F.vacuum
      by_cases ho:actualGroundWordParity l=true
      · rw [hOddZero l ho]
        simp
      · rw [actualGroundAtomCorner_apply,hinc,←ContinuousLinearMap.mul_apply,hGrade.eq,
          ContinuousLinearMap.mul_apply,actualGroundAtomWord_grade l F.vacuum F.evenVacuum,if_neg ho]
    | zero=>simp
    | add a b _ _ ha hb=>simp [map_add,ha,hb]
    | smul c a _ ha=>simp [map_smul,ha]
  have hClosed:IsClosed {v:H|F.grade.sign v=v}:=isClosed_eq F.grade.sign.continuous continuous_id
  have hm: v∈closure (↑K:Set H):=by
    change v∈closure (↑(Submodule.span ℂ (range (fun l:List (ActualGroundAtom F)=>actualGroundAtomCorner l F.vacuum))):Set H)
    rw [actualGroundCorner_cyclic F hDense hGround]
    exact ⟨v,hv⟩
  exact closure_minimal hK hClosed hm

#print axioms XuGap.actualGroundAtomWord_grade
#print axioms XuGap.actualCommonGround_even
end XuGap
