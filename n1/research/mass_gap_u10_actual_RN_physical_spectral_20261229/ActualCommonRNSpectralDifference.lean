import XuGap.ActualCommonRNSpectralSubsequence
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

include hDense hGround hTrans in
theorem actualRNDifference_ae (u v:H):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      (actualCommonCentralRN p P (u-v) l:ℂ)=
        actualCommonCentralRNGram p P u u l-actualCommonCentralRNGram p P u v l-
        actualCommonCentralRNGram p P v u l+actualCommonCentralRNGram p P v v l:=by
  let w:ℕ→H:=fun n=>if n=0 then u else v
  let a:Fin 2→ℂ:=![1,-1]
  filter_upwards [actualCommonRNGramQuad_ae p P hDense hGround hTrans w a] with l hl
  change actualCommonRNGramQuad p P w a l=(actualCommonCentralRN p P (∑ i,a i•w i) l:ℂ) at hl
  simp [actualCommonRNGramQuad,Fin.sum_univ_two,w,a,sub_eq_add_neg] at hl ⊢
  simpa only [add_assoc] using hl.symm

include hDense hGround hTrans in
/-- Common fiber basis differences have exactly the original RN norm
density, including the cross terms, before any convergence is claimed. -/
theorem actualRNGramBasisDifference_ae (w:ℕ→H):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      ∀ i j:ℕ,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ‖actualGramFiberBasis G h.1 h.2 i-actualGramFiberBasis G h.1 h.2 j‖^2=
        actualCommonCentralRN p P (w i-w j) l:=by
  have he:=ae_all_iff.2 (fun i=>ae_all_iff.2 (fun j=>actualRNDifference_ae p P hDense hGround hTrans (w i) (w j)))
  filter_upwards [he] with l hl
  intro h i j
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  rw [←inner_self_eq_norm_sq (𝕜:=ℂ),inner_sub_left,inner_sub_right,inner_sub_right]
  simp only [actualGramFiberBasis_read]
  rw [←Complex.ofReal_re (actualCommonCentralRN p P (w i-w j) l),hl i j]
  simp only [RCLike.re_eq_complex_re,Complex.sub_re,Complex.add_re]
  ring

#print axioms XuGap.actualRNDifference_ae
#print axioms XuGap.actualRNGramBasisDifference_ae
end XuGap
