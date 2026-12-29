import XuGap.ActualCommonRNSpectralChosenMeasureLocalized
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import XuGap.ActualCommonRNSpectralLocalizedCompact
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported InnerProductSpace Function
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
theorem actualRNChosenMeasure_openLocated (i:ℕ) (A:Set Λ) (hA:MeasurableSet A)
    (O:Set FourMomentum) (hO:IsOpen O):
    (∫⁻ l in A,actualRNChosenMeasure p P w B r hMem choice i l O ∂actualCommonCenterMeasure p P)=
      S.μ (p A (w i)) O:=by
  let μ:=actualCommonCenterMeasure p P
  let ν:=actualRNChosenMeasure p P w B r hMem choice i
  let ρ:=S.μ (p A (w i))
  obtain ⟨c,hPos,hMono,hSup⟩:=actualSpectralOpenApprox O hO
  have hm(n:ℕ):Measurable (fun p=>ENNReal.ofReal (c n p)):=
    ENNReal.continuous_ofReal.measurable.comp (c n).continuous.measurable
  have he(l:Λ):ν l O=⨆ n,∫⁻ q,ENNReal.ofReal (c n q) ∂ν l:=by
    have hs:=lintegral_iSup (μ:=ν l) hm hMono
    simp_rw [hSup] at hs
    rwa [lintegral_indicator hO.measurableSet,lintegral_const,one_mul,Measure.restrict_apply_univ] at hs
  have eρ:ρ O=⨆ n,∫⁻ q,ENNReal.ofReal (c n q) ∂ρ:=by
    have hs:=lintegral_iSup (μ:=ρ) hm hMono
    simp_rw [hSup] at hs
    rwa [lintegral_indicator hO.measurableSet,lintegral_const,one_mul,Measure.restrict_apply_univ] at hs
  change (∫⁻ l in A,ν l O ∂μ)=ρ O
  rw [eρ]
  simp_rw [he]
  have hMeas(n:ℕ):AEMeasurable (fun l=>∫⁻ q,ENNReal.ofReal (c n q) ∂ν l) (μ.restrict A):=by
    have hI(l:Λ):Integrable (c n:FourMomentum→ℝ) (ν l):=
      (c n).continuous.integrable_of_hasCompactSupport (c n).hasCompactSupport
    have e(l:Λ):(∫⁻ q,ENNReal.ofReal (c n q) ∂ν l)=ENNReal.ofReal (∫ q,c n q ∂ν l):=
      (ofReal_integral_eq_lintegral_ofReal (hI l) (Eventually.of_forall (hPos n))).symm
    simp_rw [e]
    have h0:=actualRNChosenMeasure_compact_ae p P w B r hMem choice hDense hGround hTrans hr hSome i (c n)
    have hM:AEMeasurable (fun l=>∫ q,c n q ∂ν l) μ:=
      (Complex.continuous_re.measurable.comp (actualCommonCentralRNGram_measurable p P (w i) (S.read (actualCompactRealSymbol (c n)) (w i)))).aemeasurable.congr
        (h0.mono (fun _ h=>h.symm))
    exact (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hM).restrict
  have hMonoL:Monotone (fun n l=>∫⁻ q,ENNReal.ofReal (c n q) ∂ν l):=fun n m hnm l=>lintegral_mono (hMono hnm)
  rw [lintegral_iSup' hMeas (Eventually.of_forall (fun l n m hnm=>hMonoL hnm l))]
  congr 1
  funext n
  have hI(l:Λ):Integrable (c n:FourMomentum→ℝ) (ν l):=
    (c n).continuous.integrable_of_hasCompactSupport (c n).hasCompactSupport
  simp_rw [←ofReal_integral_eq_lintegral_ofReal (hI _) (Eventually.of_forall (hPos n))]
  exact actualRNChosenMeasure_compactLocated p P w B r hMem choice hDense hGround hTrans hr hSome i (c n) (hPos n) A hA

include hDense hGround hTrans hr hSome in
/-- Exact selected Borel spectral disintegration, localized to every
measurable original central region. This identifies the selected
scalar measure with the ORIGINAL spectral read on the same section. -/
theorem actualRNChosenMeasure_borelLocated (i:ℕ) (A:Set Λ) (hA:MeasurableSet A)
    (O:Set FourMomentum) (hO:MeasurableSet O):
    (∫⁻ l in A,actualRNChosenMeasure p P w B r hMem choice i l O ∂actualCommonCenterMeasure p P)=
      S.μ (p A (w i)) O:=by
  let μ:=actualCommonCenterMeasure p P
  let ν:=actualRNChosenMeasure p P w B r hMem choice i
  let ρ:=S.μ (p A (w i))
  letI:IsFiniteMeasure ρ:=S.finite _
  have hu:(∫⁻ l in A,ν l univ ∂μ)=ρ univ:=
    actualRNChosenMeasure_openLocated p P w B r hMem choice hDense hGround hTrans hr hSome i A hA univ isOpen_univ
  change (∫⁻ l in A,ν l O ∂μ)=ρ O
  induction O,hO using MeasurableSet.induction_on_open with
  | isOpen U hU=>exact actualRNChosenMeasure_openLocated p P w B r hMem choice hDense hGround hTrans hr hSome i A hA U hU
  | compl U hU ih=>
    simp only [measure_compl hU (measure_ne_top _ _)]
    rw [lintegral_sub' ((actualRNChosenMeasure_borelMeasurable p P w B r hMem choice hDense hGround hTrans hr hSome i U hU).restrict)
      (by rw [ih];exact measure_ne_top _ _) (Eventually.of_forall (fun l=>measure_mono (subset_univ U))),hu,ih]
  | iUnion f hd hfm ih=>
    simp only [measure_iUnion hd hfm]
    rw [lintegral_tsum (fun n=>(actualRNChosenMeasure_borelMeasurable p P w B r hMem choice hDense hGround hTrans hr hSome i _ (hfm n)).restrict)]
    exact tsum_congr ih
#print axioms XuGap.actualRNChosenMeasure_openLocated
#print axioms XuGap.actualRNChosenMeasure_borelLocated
end XuGap
