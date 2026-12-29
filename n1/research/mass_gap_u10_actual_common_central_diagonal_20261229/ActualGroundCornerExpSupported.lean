import XuGap.ActualGroundCornerExpUnitary
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}

theorem actualGroundCut_selfadjoint : ContinuousLinearMap.adjoint (S.cut 0)=S.cut 0:=by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right,(S.cut_band 0).hermitian]

omit [CompleteSpace H] in
theorem actualGroundCut_idem : S.cut 0*S.cut 0=S.cut 0:=by
  apply ContinuousLinearMap.ext
  intro v
  exact (S.cut_band 0).idem v

theorem actualGroundCorner_cutComm (l:List (ActualGroundAtom F)):Commute (S.cut 0) (actualGroundAtomCorner l):=by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,actualGroundAtomCorner,
    actualGroundWordCorner_left F,actualGroundWordCorner_right F]

def actualGroundExpSupported (A:H→L[ℂ]H) (t:ℝ):H→L[ℂ]H:=actualGroundExp A t*S.cut 0

theorem actualGroundExpSupported_props (A:H→L[ℂ]H) (t:ℝ)
    (hA:IsSelfAdjoint A) (hAE:Commute A (S.cut 0))
    (hAC:∀ l:List (ActualGroundAtom F),Commute A (actualGroundAtomCorner l)):
    let Z:=actualGroundExpSupported (S:=S) A t
    ContinuousLinearMap.adjoint Z*Z=S.cut 0 ∧
    ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint Z)*ContinuousLinearMap.adjoint Z=S.cut 0 ∧
    S.cut 0*Z=Z ∧ S.cut 0*ContinuousLinearMap.adjoint Z=ContinuousLinearMap.adjoint Z ∧
    (∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l)) ∧
    (∀ l:List (ActualGroundAtom F),Commute (ContinuousLinearMap.adjoint Z) (actualGroundAtomCorner l)):=by
  let U:=actualGroundExp A t
  let E:=S.cut 0
  let Z:=U*E
  have hE:ContinuousLinearMap.adjoint E=E:=actualGroundCut_selfadjoint (S:=S)
  have hEE:E*E=E:=actualGroundCut_idem (S:=S)
  have hU:star U*U=1:=unitary.star_mul_self_of_mem (actualGroundExp_unitary A hA t)
  have hU':U*star U=1:=unitary.mul_star_self_of_mem (actualGroundExp_unitary A hA t)
  have hUE:Commute U E:=actualGroundExp_commute A E hAE t
  have hAdj:ContinuousLinearMap.adjoint Z=E*star U:=by
    change ContinuousLinearMap.adjoint (U*E)=E*star U
    rw [←ContinuousLinearMap.star_eq_adjoint,star_mul,ContinuousLinearMap.star_eq_adjoint E,hE]
  have hz:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l):=
    fun l=>(actualGroundExp_commute A _ (hAC l) t).mul_left (actualGroundCorner_cutComm l)
  change ContinuousLinearMap.adjoint Z*Z=E ∧
    ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint Z)*ContinuousLinearMap.adjoint Z=E ∧
    E*Z=Z ∧ E*ContinuousLinearMap.adjoint Z=ContinuousLinearMap.adjoint Z ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_,hz,actualGroundCorner_commAdjoint Z hz⟩
  · rw [hAdj]
    change (E*star U)*(U*E)=E
    calc
      _=E*(star U*U)*E:=by noncomm_ring
      _=E:=by rw [hU,mul_one,hEE]
  · rw [ContinuousLinearMap.adjoint_adjoint,hAdj]
    change (U*E)*(E*star U)=E
    calc
      _=U*(E*E)*star U:=by noncomm_ring
      _=E:=by rw [hEE, hUE.eq,mul_assoc,hU',mul_one]
  · change E*(U*E)=U*E
    rw [←mul_assoc,←hUE.eq,mul_assoc,hEE]
  · rw [hAdj,←mul_assoc,hEE]

#print axioms XuGap.actualGroundCut_selfadjoint
#print axioms XuGap.actualGroundCut_idem
#print axioms XuGap.actualGroundCorner_cutComm
#print axioms XuGap.actualGroundExpSupported_props
end XuGap
