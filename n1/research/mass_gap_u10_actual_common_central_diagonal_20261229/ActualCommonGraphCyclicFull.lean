import XuGap.ActualCommonGraphCyclicDerivative
noncomputable section
open Set
open scoped ComplexConjugate
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

include hDense hGround hTrans in
theorem actualCommonGraphVacuum_corner (l:List (ActualGroundAtom F)):
    actualGroundAtomCorner l F.vacuum∈(actualCommonGraphVacuum F).topologicalClosure:=by
  let A:=actualGroundAtomCorner l
  let B:=A+star A
  let C:=Complex.I•(A-star A)
  have hB:IsSelfAdjoint B:=by
    change star (A+star A)=A+star A
    rw [star_add,star_star,add_comm]
  have hC:IsSelfAdjoint C:=by
    change star (Complex.I•(A-star A))=Complex.I•(A-star A)
    rw [star_smul,show star Complex.I = -Complex.I from Complex.conj_I,star_sub,star_star,neg_smul,show star A - A = -(A-star A) by abel,smul_neg,neg_neg]
  have hAE:Commute A (S.cut 0):=(actualGroundCorner_cutComm l).symm
  have hAdjE:Commute (star A) (S.cut 0):=by
    rw [ContinuousLinearMap.star_eq_adjoint,actualGroundAtomCorner_adjoint]
    exact (actualGroundCorner_cutComm _).symm
  have hBE:Commute B (S.cut 0):=hAE.add_left hAdjE
  have hCE:Commute C (S.cut 0):=(hAE.sub_left hAdjE).smul_left _
  have hAC (q:List (ActualGroundAtom F)):Commute A (actualGroundAtomCorner q):=
    actualGroundCorner_exactComm F hTrans l q
  have hAdjC (q:List (ActualGroundAtom F)):Commute (star A) (actualGroundAtomCorner q):=by
    rw [ContinuousLinearMap.star_eq_adjoint,actualGroundAtomCorner_adjoint]
    exact actualGroundCorner_exactComm F hTrans _ q
  have hBC (q:List (ActualGroundAtom F)):Commute B (actualGroundAtomCorner q):=
    (hAC q).add_left (hAdjC q)
  have hCC (q:List (ActualGroundAtom F)):Commute C (actualGroundAtomCorner q):=
    ((hAC q).sub_left (hAdjC q)).smul_left _
  let D:=(actualCommonGraphVacuum F).topologicalClosure
  have hBv:B F.vacuum∈D:=actualCommonGraphVacuum_selfadjoint hDense hGround hTrans B hB hBE hBC
  have hCv:C F.vacuum∈D:=actualCommonGraphVacuum_selfadjoint hDense hGround hTrans C hC hCE hCC
  have he:((1/2:ℂ)•(B F.vacuum-Complex.I•C F.vacuum))=A F.vacuum:=by
    unfold B C
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,smul_smul,Complex.I_mul_I,neg_one_smul]
    module
  exact he ▸ D.smul_mem (1/2:ℂ) (D.sub_mem hBv (D.smul_mem Complex.I hCv))

include hDense hGround hTrans in
theorem actualCommonGraphVacuum_cyclic:
    closure (↑(actualCommonGraphVacuum F):Set H)=
      (↑(LinearMap.range (S.cut 0).toLinearMap):Set H):=by
  let D:=(actualCommonGraphVacuum F).topologicalClosure
  let K:=Submodule.span ℂ (range (fun l:List (ActualGroundAtom F)=>actualGroundAtomCorner l F.vacuum))
  have hK:K≤D:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    exact actualCommonGraphVacuum_corner hDense hGround hTrans l
  have hRange:IsClosed (↑(LinearMap.range (S.cut 0).toLinearMap):Set H):=by
    have h : (↑(LinearMap.range (S.cut 0).toLinearMap):Set H)={v:H|S.cut 0 v=v}:=by
      ext v
      constructor
      · rintro ⟨u,rfl⟩
        exact (S.cut_band 0).idem u
      · intro hv
        exact ⟨v,hv⟩
    rw [h]
    exact isClosed_eq (S.cut 0).continuous continuous_id
  have hAtom:∀ y:Momentum,∀ A:F.fields univ,∃ B:F.fields univ,∀ v:S.resolution.smooth,
      S.translate y (A.val.act v)=B.val.act (S.translate y v):=by
    intro y A
    obtain ⟨a,ha⟩:=actualGroundAtom_field_surjective F A
    refine ⟨(a.shift y).field,?_⟩
    intro u
    rw [←ha]
    exact hTrans a.i a.f a.compact y u
  apply subset_antisymm
  · apply closure_minimal _ hRange
    rintro _ ⟨A,hA,rfl⟩
    exact ⟨A F.vacuum,actualSectorsComm_ground F hDense hGround hAtom A hA⟩
  · intro v hv
    have hKc: v∈closure (↑K:Set H):=by
      change v∈closure (↑(Submodule.span ℂ (range (fun l:List (ActualGroundAtom F)=>actualGroundAtomCorner l F.vacuum))):Set H)
      rw [actualGroundCorner_cyclic F hDense hGround]
      exact hv
    exact closure_minimal hK (actualCommonGraphVacuum F).isClosed_topologicalClosure hKc

#print axioms XuGap.actualCommonGraphVacuum_corner
#print axioms XuGap.actualCommonGraphVacuum_cyclic
end XuGap
