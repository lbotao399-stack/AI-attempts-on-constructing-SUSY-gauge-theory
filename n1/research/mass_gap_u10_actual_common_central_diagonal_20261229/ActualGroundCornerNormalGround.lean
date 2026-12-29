import XuGap.ActualGroundCornerNormalVac
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (hPair:∀ l q:List (ActualGroundAtom F),Commute (actualGroundAtomCorner l) (actualGroundAtomCorner q))
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)

include hPair hDense hGround in
theorem actualGroundCorner_normalGround (X:H→L[ℂ]H)
    (hX:∀ l:List (ActualGroundAtom F),Commute X (actualGroundAtomCorner l))
    (hE:Commute X (S.cut 0)) (v:H) (hv:S.cut 0 v=v):
    ‖ContinuousLinearMap.adjoint X v‖=‖X v‖:=by
  let D:Submodule ℂ H:=(actualGroundCornerSpan F).map (actualGroundCornerEval (F.vacuum:H))
  have hD:↑D⊆{v:H|‖ContinuousLinearMap.adjoint X v‖=‖X v‖}:=by
    rintro _ ⟨A,hA,rfl⟩
    change ‖ContinuousLinearMap.adjoint X (A F.vacuum)‖=‖X (A F.vacuum)‖
    have hY:∀ q:List (ActualGroundAtom F),Commute (X*A) (actualGroundAtomCorner q):=by
      intro q
      exact (hX q).mul_left ((actualGroundCornerSpan_comm _ (hPair q) A hA).symm)
    have hYg:S.cut 0 ((X*A) F.vacuum)=(X*A) F.vacuum:=by
      change S.cut 0 (X (A F.vacuum))=X (A F.vacuum)
      rw [←ContinuousLinearMap.mul_apply,←hE.eq,ContinuousLinearMap.mul_apply,
        actualGroundCornerSpan_support A hA]
    have hAdj:ContinuousLinearMap.adjoint (X*A)=ContinuousLinearMap.adjoint A*ContinuousLinearMap.adjoint X:=by
      rw [←ContinuousLinearMap.star_eq_adjoint,star_mul,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint]
    have hYg':S.cut 0 (ContinuousLinearMap.adjoint (X*A) F.vacuum)=ContinuousLinearMap.adjoint (X*A) F.vacuum:=by
      rw [hAdj,ContinuousLinearMap.mul_apply,actualGroundCornerSpan_support _ (actualGroundCornerSpan_adjoint A hA)]
    have h:=actualGroundCorner_normalVacuum hPair hDense hGround (X*A) hY hYg hYg'
    rw [hAdj,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply] at h
    rw [actualGroundCorner_normalNorm A (actualGroundCornerSpan_normal hPair A hA)] at h
    have hXA:=actualGroundCornerSpan_comm (ContinuousLinearMap.adjoint X)
      (actualGroundCorner_commAdjoint X hX) A hA
    rw [←ContinuousLinearMap.mul_apply,←hXA.eq,ContinuousLinearMap.mul_apply] at h
    exact h
  have hClosed:IsClosed {v:H|‖ContinuousLinearMap.adjoint X v‖=‖X v‖}:=
    isClosed_eq (ContinuousLinearMap.adjoint X).continuous.norm X.continuous.norm
  have hm:v∈closure (↑D:Set H):=by
    change v∈closure (↑((actualGroundCornerSpan F).map (actualGroundCornerEval (F.vacuum:H))):Set H)
    rw [actualGroundCornerSpan_cyclic (F:=F) hDense hGround]
    exact ⟨v,hv⟩
  exact closure_minimal hD hClosed hm

#print axioms XuGap.actualGroundCorner_normalGround
end XuGap
