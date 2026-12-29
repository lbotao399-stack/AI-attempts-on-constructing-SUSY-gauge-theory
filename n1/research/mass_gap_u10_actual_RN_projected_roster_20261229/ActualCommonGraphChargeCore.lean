import XuGap.ActualCommonGraphChargeWord
noncomputable section
open Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (X:H→L[ℂ]H)
  (hX:GraphComm S.resolution.dense (F.fields univ) X)
  (Q B:Module.End ℂ S.resolution.smooth)
  (hAdj:∀ u v:S.resolution.smooth,⟪(u:H),(Q v:H)⟫_ℂ=⟪(B u:H),(v:H)⟫_ℂ)
  (hLocalB:ActualLocalChargeAction F B)
  (hVacB:B F.vacuum=0)
  (hEtaB:B ((S.input 0).includeBand (ContinuousLinearMap.adjoint X F.vacuum))=0)

include hDense hGround hTrans hX hAdj hLocalB hVacB hEtaB in
theorem actualCommonGraph_chargeCore (v:S.resolution.smooth):
    X (Q v:H)=
      (Q ⟨X v,actualCommonGraph_smooth F hDense hGround (actualCommonGraph_atomCovariant hTrans) X hX v⟩:H):=by
  let w:S.resolution.smooth:=⟨X v,actualCommonGraph_smooth F hDense hGround (actualCommonGraph_atomCovariant hTrans) X hX v⟩
  let η:=(S.input 0).includeBand (ContinuousLinearMap.adjoint X F.vacuum)
  have hX':=actualCommonGraph_adjoint X hX
  have hη:(η:H)=ContinuousLinearMap.adjoint X F.vacuum:=
    actualCommonGraph_groundImage hDense hGround hTrans _ hX'
  change X (Q v:H)=(Q w:H)
  apply sub_eq_zero.mp
  apply actualSectorsWord_innerDetect F hDense
  intro q
  rw [inner_sub_right]
  apply sub_eq_zero.mpr
  calc
    ⟪(F.word q:H),X (Q v:H)⟫_ℂ
      =⟪ContinuousLinearMap.adjoint X (F.word q:H),(Q v:H)⟫_ℂ:=by
        rw [ContinuousLinearMap.adjoint_inner_left]
    _=⟪(actualSectorsWordAct F q η:H),(Q v:H)⟫_ℂ:=by
        rw [actualCommonGraphWord_ground F hDense _ hX' η hη]
    _=⟪(B (actualSectorsWordAct F q η):H),(v:H)⟫_ℂ:=hAdj _ _
    _=⟪ContinuousLinearMap.adjoint X (B (F.word q):H),(v:H)⟫_ℂ:=by
        rw [actualCommonGraph_chargeWord hDense hGround hTrans _ hX' B hLocalB hVacB hEtaB]
    _=⟪(B (F.word q):H),(w:H)⟫_ℂ:=ContinuousLinearMap.adjoint_inner_left _ _ _
    _=⟪(F.word q:H),(Q w:H)⟫_ℂ:=(hAdj _ _).symm

#print axioms XuGap.actualCommonGraph_chargeCore
end XuGap
