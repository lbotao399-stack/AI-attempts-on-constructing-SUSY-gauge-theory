import XuGap.ActualCommonRNSpectralChosenMeasure
import XuGap.ActualCommonRNSpectralLocalizedCompact
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported InnerProductSpace
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (w:ℕ→H) (B:ℕ→H→L[ℂ]H) (r:ℕ→ℕ→ℕ)
  (hMem:∀ f:C_c(FourMomentum,ℝ),S.read (actualCompactRealSymbol f)∈closure (range B))
variable (choice:∀ l:Λ,Option (ActualRNClosureChoice p P w B r hMem l))
variable (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (hr:∀ n i,w (r n i)=B n (w i))
  (hSome:∀ᵐ l ∂actualCommonCenterMeasure p P,(choice l).isSome)


include hDense hGround hTrans hr hSome in
/-- Actual localized compact spectral measure identity for any central
region, now stated in positive-integral form suitable for monotone class. -/
theorem actualRNChosenMeasure_compactLocated (i:ℕ) (f:C_c(FourMomentum,ℝ)) (hf:0≤f)
    (A:Set Λ) (hA:MeasurableSet A):
    (∫⁻ l in A,ENNReal.ofReal (∫ q,f q ∂actualRNChosenMeasure p P w B r hMem choice i l)
      ∂actualCommonCenterMeasure p P)=
      ∫⁻ q,ENNReal.ofReal (f q) ∂S.μ (p A (w i)):=by
  let μ:=actualCommonCenterMeasure p P
  let ν:=actualRNChosenMeasure p P w B r hMem choice i
  let g:=fun l=>(actualCommonCentralRNGram p P (w i) (S.read (actualCompactRealSymbol f) (w i)) l).re
  have hI:Integrable g μ:=Complex.reCLM.integrable_comp (actualCommonCentralRNGram_integrable p P _ _)
  have he:(fun l=>∫ q,f q ∂ν l)=ᵐ[μ]g:=actualRNChosenMeasure_compact_ae p P w B r hMem choice hDense hGround hTrans hr hSome i f
  have hInt:Integrable (fun l=>∫ q,f q ∂ν l) (μ.restrict A):=(hI.congr he.symm).integrableOn
  have hn:0≤ᵐ[μ.restrict A](fun l=>∫ q,f q ∂ν l):=Eventually.of_forall (fun l=>integral_nonneg (fun q=>hf q))
  have hread:(∫ l in A,∫ q,f q ∂ν l ∂μ)=∫ q,f q ∂S.μ (p A (w i)):=by
    rw [integral_congr_ae (he.filter_mono (ae_mono Measure.restrict_le_self))]
    exact actualRNLocalizedCompact p P hDense hGround hTrans (w i) f A hA
  haveI:=S.finite (p A (w i))
  have hi:Integrable (f:FourMomentum→ℝ) (S.μ (p A (w i))):=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  rw [←ofReal_integral_eq_lintegral_ofReal hInt hn,hread,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf)]
#print axioms XuGap.actualRNChosenMeasure_compactLocated
end XuGap
