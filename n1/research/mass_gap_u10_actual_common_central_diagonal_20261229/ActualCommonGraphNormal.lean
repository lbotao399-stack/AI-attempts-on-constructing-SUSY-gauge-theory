import XuGap.ActualGroundCornerNormalGround
noncomputable section
open Set
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (hPair:∀ l q:List (ActualGroundAtom F),Commute (actualGroundAtomCorner l) (actualGroundAtomCorner q))
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hAtom:∀ y:Momentum,∀ A:F.fields univ,∃ B:F.fields univ,∀ v:S.resolution.smooth,
    S.translate y (A.val.act v)=B.val.act (S.translate y v))

include hPair hDense hGround in
theorem actualGroundCorner_normal_operator (X:H→L[ℂ]H)
    (hX:∀ l:List (ActualGroundAtom F),Commute X (actualGroundAtomCorner l))
    (hE:Commute X (S.cut 0))
    (hE':Commute (ContinuousLinearMap.adjoint X) (S.cut 0))
    (v:H) (hv:S.cut 0 v=v):
    (ContinuousLinearMap.adjoint X*X) v=(X*ContinuousLinearMap.adjoint X) v:=by
  let A:=ContinuousLinearMap.adjoint X*X-X*ContinuousLinearMap.adjoint X
  have hSelf:ContinuousLinearMap.adjoint A=A:=by
    unfold A
    simp only [←ContinuousLinearMap.star_eq_adjoint,star_sub,star_mul,star_star]
  have hAE:Commute A (S.cut 0):=(hE'.mul_left hE).sub_left (hE.mul_left hE')
  have hq (w:H) (hw:S.cut 0 w=w):⟪w,A w⟫_ℂ=0:=by
    have hn:=actualGroundCorner_normalGround hPair hDense hGround X hX hE w hw
    unfold A
    rw [ContinuousLinearMap.sub_apply,inner_sub_right,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right X w (X w),
      ←ContinuousLinearMap.adjoint_inner_left X (ContinuousLinearMap.adjoint X w) w,inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K,hn,sub_self]
  have hAv:S.cut 0 (A v)=A v:=by
    rw [←ContinuousLinearMap.mul_apply,←hAE.eq,ContinuousLinearMap.mul_apply,hv]
  have hvAv:S.cut 0 (v+A v)=v+A v:=by rw [map_add,hv,hAv]
  have h:=hq (v+A v) hvAv
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,hq v hv,hq (A v) hAv,
    zero_add,add_zero,←ContinuousLinearMap.adjoint_inner_right,hSelf] at h
  have hz:⟪A v,A v⟫_ℂ=0:=by
    have hh:=ContinuousLinearMap.adjoint_inner_right A v (A v)
    rw [hSelf] at hh
    rw [hh] at h
    exact (add_self_eq_zero.mp h)
  have he:=inner_self_eq_zero.mp hz
  change A v=0 at he
  exact sub_eq_zero.mp he

include hPair hDense hGround hAtom in
theorem actualCommonGraph_normal (X:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X):
    Commute X (ContinuousLinearMap.adjoint X):=by
  have hX':GraphComm S.resolution.dense (F.fields univ) (ContinuousLinearMap.adjoint X):=
    actualCommonGraph_adjoint X hX
  have hC (l:List (ActualGroundAtom F)):Commute X (actualGroundAtomCorner l):=
    actualCommonGraph_corner F hDense hGround hAtom X hX (l.map ActualGroundAtom.field)
  have hE:=actualSectorsReadComm S X (actualCommonGraph_U F hDense hGround hAtom X hX) (energySymbol_bounded 0)
  have hE':=actualSectorsReadComm S (ContinuousLinearMap.adjoint X)
    (actualCommonGraph_U F hDense hGround hAtom _ hX') (energySymbol_bounded 0)
  have h:=actualGroundCorner_normal_operator hPair hDense hGround X hC hE hE' F.vacuum hGround
  exact (actualCommonGraph_faithful F hDense hGround hAtom _ _
    (actualCommonGraph_mul (ContinuousLinearMap.adjoint X) X hX' hX)
    (actualCommonGraph_mul X (ContinuousLinearMap.adjoint X) hX hX') h).symm

#print axioms XuGap.actualGroundCorner_normal_operator
#print axioms XuGap.actualCommonGraph_normal
end XuGap
