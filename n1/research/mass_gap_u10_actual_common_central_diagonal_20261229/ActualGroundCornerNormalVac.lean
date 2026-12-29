import XuGap.ActualGroundCornerNorm
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (hPair:∀ l q:List (ActualGroundAtom F),Commute (actualGroundAtomCorner l) (actualGroundAtomCorner q))
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)

theorem actualGroundCorner_commAdjoint (X:H→L[ℂ]H)
    (hX:∀ l:List (ActualGroundAtom F),Commute X (actualGroundAtomCorner l))
    (q:List (ActualGroundAtom F)):
    Commute (ContinuousLinearMap.adjoint X) (actualGroundAtomCorner q):=by
  have h:=hX (q.reverse.map ActualGroundAtom.back)
  rw [←actualGroundAtomCorner_adjoint] at h
  have hh:=congrArg ContinuousLinearMap.adjoint h.eq
  simp only [←ContinuousLinearMap.star_eq_adjoint,star_mul,star_star] at hh
  exact hh.symm

include hPair hDense hGround in
theorem actualGroundCorner_normalVacuum (X:H→L[ℂ]H)
    (hX:∀ l:List (ActualGroundAtom F),Commute X (actualGroundAtomCorner l))
    (hXg:S.cut 0 (X F.vacuum)=X F.vacuum)
    (hXg':S.cut 0 (ContinuousLinearMap.adjoint X F.vacuum)=ContinuousLinearMap.adjoint X F.vacuum):
    ‖ContinuousLinearMap.adjoint X F.vacuum‖=‖X F.vacuum‖:=by
  apply le_antisymm
  · exact actualGroundCorner_adjointNorm_le hPair hDense hGround X hX hXg'
  · have h:=actualGroundCorner_adjointNorm_le hPair hDense hGround (ContinuousLinearMap.adjoint X)
      (actualGroundCorner_commAdjoint X hX) (by simpa only [ContinuousLinearMap.adjoint_adjoint] using hXg)
    simpa only [ContinuousLinearMap.adjoint_adjoint] using h

theorem actualGroundCornerSpan_support (A:H→L[ℂ]H) (hA:A∈actualGroundCornerSpan F)
    (v:H):S.cut 0 (A v)=A v:=by
  induction hA using Submodule.span_induction with
  | mem x hx=>
    obtain ⟨l,rfl⟩:=hx
    exact actualGroundWordCorner_left F (l.map ActualGroundAtom.field) v
  | zero=>simp
  | add a b _ _ ha hb=>simp [map_add,ha,hb,ContinuousLinearMap.add_apply]
  | smul c a _ ha=>simp [map_smul,ha,ContinuousLinearMap.smul_apply]

#print axioms XuGap.actualGroundCorner_commAdjoint
#print axioms XuGap.actualGroundCorner_normalVacuum
#print axioms XuGap.actualGroundCornerSpan_support
end XuGap
