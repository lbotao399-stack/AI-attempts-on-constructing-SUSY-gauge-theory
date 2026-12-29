import XuGap.ActualCommonChargeCentralWord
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
  (hZE':S.cut 0 * ContinuousLinearMap.adjoint Z=ContinuousLinearMap.adjoint Z)
  (Q B:Module.End ℂ S.resolution.smooth)
  (hAdj:∀ u v:S.resolution.smooth,⟪(u:H),(Q v:H)⟫_ℂ=⟪(B u:H),(v:H)⟫_ℂ)
  (hLocalB:∀ A:ActualGroundAtom F,∃ q:List (ActualGroundAtom F)→₀ℂ,
    ∀ v:S.resolution.smooth,
    B (A.field.val.act v)=
      q.sum (fun l c=>c•actualGroundAtomAct l v)+
      (if A.par then -(A.field.val.act (B v)) else A.field.val.act (B v)))
  (hVacB:B F.vacuum=0)
  (hEtaB:B ((S.input 0).includeBand (ContinuousLinearMap.adjoint Z F.vacuum))=0)

include hZ' hComm' hAdj hLocalB hVacB hEtaB in
theorem actualCommonCharge_extension_core (v:S.resolution.smooth):
    actualGroundUnitaryExtend Z hZ hComm hDense hGround (Q v:H)=
      (Q ⟨actualGroundUnitaryExtend Z hZ hComm hDense hGround v,
        actualGroundUnitaryExtend_smooth Z hZ hComm hDense hGround hZE hTrans v⟩:H):=by
  let T:=actualGroundUnitaryExtend Z hZ hComm hDense hGround
  let T':=actualGroundUnitaryExtend (ContinuousLinearMap.adjoint Z) hZ' hComm' hDense hGround
  let w:S.resolution.smooth:=⟨T v,actualGroundUnitaryExtend_smooth Z hZ hComm hDense hGround hZE hTrans v⟩
  let η:= (S.input 0).includeBand (ContinuousLinearMap.adjoint Z F.vacuum)
  have hT:ContinuousLinearMap.adjoint T=T':=
    actualGroundUnitaryExtend_adjoint Z hZ hComm hDense hGround hZ' hComm'
  have hBack (q:List (F.fields univ)):
      T' (B (F.word q):H)=(B (actualSectorsWordAct F q η):H):=by
    obtain ⟨l,hl⟩:=actualGroundAtom_word_surjective F q
    have h:=actualCommonCharge_extension_word (ContinuousLinearMap.adjoint Z) hZ' hComm'
      hDense hGround B hLocalB hVacB hEtaB l
    simp only [actualGroundAtomAct,hl,actualSectorsWord_vacuum] at h
    exact h
  change T (Q v:H)=(Q w:H)
  apply sub_eq_zero.mp
  apply actualSectorsWord_innerDetect F hDense
  intro q
  rw [inner_sub_right]
  apply sub_eq_zero.mpr
  calc
    ⟪(F.word q:H), T (Q v:H)⟫_ℂ
      =⟪T' (F.word q:H),(Q v:H)⟫_ℂ:=by
        rw [←ContinuousLinearMap.adjoint_inner_left,hT]
    _=⟪(actualSectorsWordAct F q η:H),(Q v:H)⟫_ℂ:=by
        rw [actualGroundUnitaryExtend_atomWord]
    _=⟪(B (actualSectorsWordAct F q η):H),(v:H)⟫_ℂ:=hAdj _ _
    _=⟪T' (B (F.word q):H),(v:H)⟫_ℂ:=by rw [hBack]
    _=⟪(B (F.word q):H),(w:H)⟫_ℂ:=by
        rw [←hT,ContinuousLinearMap.adjoint_inner_left]
    _=⟪(F.word q:H),(Q w:H)⟫_ℂ:=(hAdj _ _).symm

#print axioms XuGap.actualCommonCharge_extension_core
end XuGap
