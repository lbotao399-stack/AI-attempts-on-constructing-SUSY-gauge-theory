import XuGap.ActualScaledReadTimeRaw
import XuGap.ActualNativeEq15ScaledRead
import XuGap.ActualCoreEqRawWindows
import XuGap.ActualGeneratorWeak

noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
variable (i : ι) (e : ℝ) (he:0<e) (a:ℂ) (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ))

include he hf in
set_option maxHeartbeats 1500000 in
theorem actualScaledRead_time_core :
    let Q:=(↑(e⁻¹):ℂ) • X.fields.susy.P 0
    let F:=a • (X.fields.smear i (actualScaleProfile e f)).act
    let F' :=a • (X.fields.smear i (actualScaleProfile e (actualTimeDiffTest f))).act
    Q*F-F*Q=F' := by
  let Q:=(↑(e⁻¹):ℂ) • X.fields.susy.P 0
  let F:=a • (X.fields.smear i (actualScaleProfile e f)).act
  let F':=a • (X.fields.smear i (actualScaleProfile e (actualTimeDiffTest f))).act
  let g:=actualConjugateSpaceTest f
  let g':=actualConjugateSpaceTest (actualTimeDiffTest f)
  let G:=star a • (X.fields.smear (X.fields.conjugate i) (actualScaleProfile e g)).act
  let G':=star a • (X.fields.smear (X.fields.conjugate i) (actualScaleProfile e g')).act
  have hg:HasCompactSupport (⇑g:Momentum→ℂ):=by
    change IsCompact (tsupport ⇑(actualConjugateSpaceTest f))
    rw [actualConjugateSpaceTest_tsupport f]
    exact hf
  have hgf:∀ x:Momentum,g x=star (f x):=actualConjugateSpaceTest_apply f
  have hfc:=actualTimeDiffTest_compact f hf
  have hgc:HasCompactSupport (⇑g':Momentum→ℂ):=by
    change IsCompact (tsupport ⇑(actualConjugateSpaceTest (actualTimeDiffTest f)))
    rw [actualConjugateSpaceTest_tsupport]
    exact hfc
  have hgg:∀ x:Momentum,g' x=star (actualTimeDiffTest f x):=actualConjugateSpaceTest_apply _
  have hFG : ∀ u v:S.resolution.smooth,⟪(F u:H),(v:H)⟫_ℂ=⟪(u:H),(G v:H)⟫_ℂ :=
    actualScaledSmear_formal X i f g hf hg hgf e he a
  have hf' : ∀ u v:S.resolution.smooth,⟪(F' u:H),(v:H)⟫_ℂ=⟪(u:H),(G' v:H)⟫_ℂ :=
    actualScaledSmear_formal X i (actualTimeDiffTest f) g' hfc hgc hgg e he a
  have hQ (u v:S.resolution.smooth):⟪(Q u:H),(v:H)⟫_ℂ=⟪(u:H),(Q v:H)⟫_ℂ := by
    change ⟪(↑(e⁻¹):ℂ) • (X.fields.susy.P 0 u:H),(v:H)⟫_ℂ=
      ⟪(u:H),(↑(e⁻¹):ℂ) • (X.fields.susy.P 0 v:H)⟫_ℂ
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]
    exact congrArg (fun z:ℂ=>(↑(e⁻¹):ℂ)*z)
      (actualGenerator_symmetric S 0 (X.fields.susy.P 0) (X.generators 0) u v)
  refine actualCore_eq_of_rawWindows S e he (Q*F-F*Q) F' (G*Q-Q*G) G' ?_ hf' ?_
  · intro u v
    simp only [LinearMap.sub_apply,Module.End.mul_apply,Submodule.coe_sub,inner_sub_left,inner_sub_right]
    rw [hQ,hFG,hFG,hQ]
  · exact actualScaledRead_time_raw X i e he a f hf

#print axioms XuGap.ActualUltraPreHilbert.actualScaledRead_time_core
end ActualUltraPreHilbert
end XuGap
