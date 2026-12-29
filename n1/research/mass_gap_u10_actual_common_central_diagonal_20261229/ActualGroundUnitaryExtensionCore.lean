import XuGap.ActualGroundUnitaryExtensionBackWord
noncomputable section
open Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (Z:H→L[ℂ]H)
  (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
  (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hZE:S.cut 0 * Z=Z)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (hZ':ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint Z)*ContinuousLinearMap.adjoint Z=S.cut 0)
  (hComm':∀ l:List (ActualGroundAtom F),Commute (ContinuousLinearMap.adjoint Z) (actualGroundAtomCorner l))

include hZ' hComm' in
theorem actualGroundUnitaryExtend_core (A:F.fields univ) (v:S.resolution.smooth):
    actualGroundUnitaryExtend Z hZ hComm hDense hGround (A.val.act v:H)=
      (A.val.act ⟨actualGroundUnitaryExtend Z hZ hComm hDense hGround v,
        actualGroundUnitaryExtend_smooth Z hZ hComm hDense hGround hZE hTrans v⟩:H):=by
  let T:=actualGroundUnitaryExtend Z hZ hComm hDense hGround
  let T':=actualGroundUnitaryExtend (ContinuousLinearMap.adjoint Z) hZ' hComm' hDense hGround
  let w:S.resolution.smooth:=⟨T v,actualGroundUnitaryExtend_smooth Z hZ hComm hDense hGround hZE hTrans v⟩
  let η:= (S.input 0).includeBand (ContinuousLinearMap.adjoint Z F.vacuum)
  have hT:ContinuousLinearMap.adjoint T=T':=
    actualGroundUnitaryExtend_adjoint Z hZ hComm hDense hGround hZ' hComm'
  change T (A.val.act v:H)=(A.val.act w:H)
  apply sub_eq_zero.mp
  apply actualSectorsWord_innerDetect F hDense
  intro q
  rw [inner_sub_right]
  apply sub_eq_zero.mpr
  calc
    ⟪(F.word q:H), T (A.val.act v:H)⟫_ℂ
      =⟪T' (F.word q:H),(A.val.act v:H)⟫_ℂ:=by
        rw [←ContinuousLinearMap.adjoint_inner_left,hT]
    _=⟪(actualSectorsWordAct F q η:H),(A.val.act v:H)⟫_ℂ:=by
        rw [actualGroundUnitaryExtend_atomWord]
    _=⟪(A.val.back (actualSectorsWordAct F q η):H),(v:H)⟫_ℂ:=by
        have hh:=congrArg conj (A.val.formal v (actualSectorsWordAct F q η))
        simp only [inner_conj_symm] at hh
        exact hh
    _=⟪T' (A.val.back (F.word q):H),(v:H)⟫_ℂ:=by
        rw [actualGroundUnitaryExtend_backWord]
    _=⟪(A.val.back (F.word q):H),(w:H)⟫_ℂ:=by
        rw [←hT,ContinuousLinearMap.adjoint_inner_left]
    _=⟪(F.word q:H),(A.val.act w:H)⟫_ℂ:=by
        have hh:=congrArg conj (A.val.formal w (F.word q))
        simp only [inner_conj_symm] at hh
        exact hh.symm

#print axioms XuGap.actualGroundUnitaryExtend_core
end XuGap
