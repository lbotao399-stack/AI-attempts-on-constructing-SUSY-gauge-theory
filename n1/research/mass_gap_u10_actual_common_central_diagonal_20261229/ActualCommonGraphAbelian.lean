import XuGap.ActualCommonGraphNormal
noncomputable section
open Set
open scoped ComplexConjugate
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (hPair:∀ l q:List (ActualGroundAtom F),Commute (actualGroundAtomCorner l) (actualGroundAtomCorner q))
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hAtom:∀ y:Momentum,∀ A:F.fields univ,∃ B:F.fields univ,∀ v:S.resolution.smooth,
    S.translate y (A.val.act v)=B.val.act (S.translate y v))

include hPair hDense hGround hAtom in
theorem actualCommonGraph_polarAdd (X Y:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X)
    (hY:GraphComm S.resolution.dense (F.fields univ) Y):
    X*ContinuousLinearMap.adjoint Y+Y*ContinuousLinearMap.adjoint X=
      ContinuousLinearMap.adjoint X*Y+ContinuousLinearMap.adjoint Y*X:=by
  have hx:=actualCommonGraph_normal hPair hDense hGround hAtom X hX
  have hy:=actualCommonGraph_normal hPair hDense hGround hAtom Y hY
  have hz:=actualCommonGraph_normal hPair hDense hGround hAtom (X+Y) (actualCommonGraph_add X Y hX hY)
  calc
    _=(X+Y)*ContinuousLinearMap.adjoint (X+Y)
        -(X*ContinuousLinearMap.adjoint X+Y*ContinuousLinearMap.adjoint Y):=by
      simp only [←ContinuousLinearMap.star_eq_adjoint,star_add,add_mul,mul_add]
      abel
    _=ContinuousLinearMap.adjoint (X+Y)*(X+Y)
        -(X*ContinuousLinearMap.adjoint X+Y*ContinuousLinearMap.adjoint Y):=by rw [hz.eq]
    _=_:=by
      rw [hx.eq,hy.eq]
      simp only [←ContinuousLinearMap.star_eq_adjoint,star_add,add_mul,mul_add]
      abel

include hPair hDense hGround hAtom in
theorem actualCommonGraph_commAdj (X Y:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X)
    (hY:GraphComm S.resolution.dense (F.fields univ) Y):
    Commute Y (ContinuousLinearMap.adjoint X):=by
  have h1:=actualCommonGraph_polarAdd hPair hDense hGround hAtom X Y hX hY
  have h2:=actualCommonGraph_polarAdd hPair hDense hGround hAtom X (Complex.I•Y) hX
    (actualCommonGraph_smul Complex.I Y hY)
  have hAdj: ContinuousLinearMap.adjoint (Complex.I•Y)=(-Complex.I)•ContinuousLinearMap.adjoint Y:=by
    rw [←ContinuousLinearMap.star_eq_adjoint,star_smul,ContinuousLinearMap.star_eq_adjoint]
    exact congrArg (fun c:ℂ=>c•ContinuousLinearMap.adjoint Y) Complex.conj_I
  rw [hAdj,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm] at h2
  have h2':-(X*ContinuousLinearMap.adjoint Y)+Y*ContinuousLinearMap.adjoint X=
      ContinuousLinearMap.adjoint X*Y-(ContinuousLinearMap.adjoint Y*X):=by
    have h:=congrArg (fun A:H→L[ℂ]H=>(-Complex.I)•A) h2
    simp only [smul_add,smul_smul,neg_mul, mul_neg,neg_neg,Complex.I_mul_I,
      neg_one_smul,one_smul,sub_eq_add_neg] at h ⊢
    exact h
  have hs:=congrArg₂ (·+·) h1 h2'
  have hh:(2:ℂ)•(Y*ContinuousLinearMap.adjoint X)=(2:ℂ)•(ContinuousLinearMap.adjoint X*Y):=by
    calc
      _=(X*ContinuousLinearMap.adjoint Y+Y*ContinuousLinearMap.adjoint X)+
        (-(X*ContinuousLinearMap.adjoint Y)+Y*ContinuousLinearMap.adjoint X):=by
          rw [two_smul]
          abel
      _=(ContinuousLinearMap.adjoint X*Y+ContinuousLinearMap.adjoint Y*X)+
        (ContinuousLinearMap.adjoint X*Y-ContinuousLinearMap.adjoint Y*X):=hs
      _=_:=by rw [two_smul]; abel
  have h:=congrArg (fun A:H→L[ℂ]H=>(2:ℂ)⁻¹•A) hh
  simpa only [inv_smul_smul₀ (by norm_num : (2:ℂ)≠0)] using h

include hPair hDense hGround hAtom in
theorem actualCommonGraph_abelian (X Y:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X)
    (hY:GraphComm S.resolution.dense (F.fields univ) Y):
    Commute X Y:=by
  have h:=actualCommonGraph_commAdj hPair hDense hGround hAtom (ContinuousLinearMap.adjoint X) Y
      (actualCommonGraph_adjoint X hX) hY
  rw [ContinuousLinearMap.adjoint_adjoint] at h
  exact h.symm

#print axioms XuGap.actualCommonGraph_polarAdd
#print axioms XuGap.actualCommonGraph_commAdj
#print axioms XuGap.actualCommonGraph_abelian
end XuGap
