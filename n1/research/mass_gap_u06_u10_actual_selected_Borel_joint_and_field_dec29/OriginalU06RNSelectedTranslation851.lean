import XuGap.OriginalU06RNSelectedContinuum851
import XuGap.OriginalU06ActualTransport851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped SchwartzMap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S)

theorem originalU06RNSelectedTranslation851 (f:SpaceTest) (x:Momentum) (j:ℕ):
    S.move x*(originalU06RNFullRegister851 M f).cols j=
      (originalU06RNFullRegister851 M (actualTestShift x f)).cols j*S.move x:=by
  let A:=originalU06RNFullRegister851 M f
  let B:=originalU06RNFullRegister851 M (actualTestShift x f)
  have hBand:Commute (S.resolution.band j) (S.move x):=
    actualSpectralRead_commMove S (slice_bounded j) x
  apply ContinuousLinearMap.ext
  intro v
  have hA:A.cols j (S.resolution.band j v)=A.cols j v:=
    congrArg (fun E:H→L[ℂ]H=>E v) (originalU06RNFullSupport851 M f j)
  have hB:B.cols j (S.resolution.band j (S.move x v))=B.cols j (S.move x v):=
    congrArg (fun E:H→L[ℂ]H=>E (S.move x v)) (originalU06RNFullSupport851 M (actualTestShift x f) j)
  have hComm:S.resolution.band j (S.move x v)=S.move x (S.resolution.band j v):=
    congrArg (fun E:H→L[ℂ]H=>E v) hBand.eq
  have hX:S.translate x ⟨S.resolution.band j v,S.resolution.band_smooth j v⟩=
    ⟨S.resolution.band j (S.move x v),S.resolution.band_smooth j (S.move x v)⟩:=by
    apply Subtype.ext
    exact hComm.symm
  have h:=originalU06ActualSmear_shift851 M x f (actualTestShift x f)
    (fun y=>by rw [actualTestShift_apply,add_sub_cancel_right])
    ⟨S.resolution.band j v,S.resolution.band_smooth j v⟩
  rw [←originalU06RNFullRegister_act851,←originalU06RNFullRegister_act851,hX] at h
  have hn:=congrArg Subtype.val h
  change (B.act ⟨S.resolution.band j (S.move x v),S.resolution.band_smooth j (S.move x v)⟩:H)=
      S.move x (A.act ⟨S.resolution.band j v,S.resolution.band_smooth j v⟩:H) at hn
  rw [B.onBand,A.onBand,hA,hB] at hn
  exact hn.symm

#print axioms originalU06RNSelectedTranslation851
end
end XuGap.NativeSchwartz
