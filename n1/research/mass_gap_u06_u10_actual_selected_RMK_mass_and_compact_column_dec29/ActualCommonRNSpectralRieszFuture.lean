import XuGap.ActualCommonRNSpectralRiesz
import XuGap.ActualCommonRNSpectralCompactCost
import XuGap.ActualCommonRNSpectralFutureBump
noncomputable section
open Set MeasureTheory Topology Filter
open scoped CompactlySupported InnerProductSpace
namespace XuGap
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 (S:JointSpectrum H) (B:ℕ→H→L[ℂ]H)
 (R:closure (range B)→K→L[ℂ]K)
 (hMem:∀ f:C_c(FourMomentum,ℝ),S.read (actualCompactRealSymbol f)∈closure (range B))
 (hA:∀ x y:closure (range B), (x:H→L[ℂ]H)+(y:H→L[ℂ]H)∈closure (range B))
 (hAR:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)+(y:H→L[ℂ]H),hA x y⟩=R x+R y)
 (hC:∀ c:ℂ,∀ x:closure (range B),c•(x:H→L[ℂ]H)∈closure (range B))
 (hCR:∀ c:ℂ,∀ x:closure (range B),R ⟨c•(x:H→L[ℂ]H),hC c x⟩=c•R x)
 (hM:∀ x y:closure (range B), (x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B))
 (hMR:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hM x y⟩=R x*R y)
 (hS:∀ x:closure (range B), star (x:H→L[ℂ]H)∈closure (range B))
 (hSR:∀ x:closure (range B),R ⟨star (x:H→L[ℂ]H),hS x⟩=star (R x))



include hMR hSR in
/-- The constructed selected Riesz spectral measure has the ORIGINAL
future support. This uses true original zero reads and no extra choice
of spectral measure or positivity axiom. -/
theorem actualSelectedCompactMeasure_future (v:K):
    actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v
      {p|p.1<‖p.2‖}=0:=by
  let μ:=actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v
  letI : μ.Regular := by
    dsimp [μ,actualSelectedCompactMeasure,RealRMK.rieszMeasure]
    infer_instance
  letI : IsFiniteMeasureOnCompacts μ:=inferInstance
  have hmeas (n:ℕ):Measurable (fun p=>ENNReal.ofReal (actualFutureBump n p)):=
    ENNReal.continuous_ofReal.measurable.comp (actualFutureBump n).continuous.measurable
  have hzero (n:ℕ):actualCompactSelectedRead S B R hMem (actualFutureBump n)=0:=by
    have hz: (⟨S.read (actualCompactRealSymbol (actualFutureBump n)),hMem _⟩:closure (range B))=
      ⟨S.read (actualCompactRealSymbol 0),hMem _⟩:=by
      apply Subtype.ext
      change S.read (actualCompactRealSymbol (actualFutureBump n))=S.read (actualCompactRealSymbol 0)
      rw [actualFutureBump_original_zero]
      simpa [actualCompactRealSymbol] using S.zero.symm
    unfold actualCompactSelectedRead
    rw [hz]
    exact actualCompactSelectedRead_zero S B R hMem hC hCR
  have he (n:ℕ):(∫⁻ p,ENNReal.ofReal (actualFutureBump n p) ∂μ)=0:=by
    rw [←ofReal_integral_eq_lintegral_ofReal]
    · rw [actualSelectedCompactMeasure_read,hzero,ContinuousLinearMap.zero_apply,inner_zero_right,Complex.zero_re,ENNReal.ofReal_zero]
    · change Integrable (actualFutureBump n:FourMomentum→ℝ) μ
      exact (actualFutureBump n).continuous.integrable_of_hasCompactSupport (actualFutureBump n).hasCompactSupport
    · exact Eventually.of_forall (actualFutureBump_nonneg n)
  have hs:MeasurableSet {p:FourMomentum|p.1<‖p.2‖}:=(isOpen_lt continuous_fst continuous_snd.norm).measurableSet
  have hsup: (∫⁻ p,(⨆ n,ENNReal.ofReal (actualFutureBump n p)) ∂μ)=μ {p|p.1<‖p.2‖}:=by
    simp_rw [actualFutureBump_sup]
    change (∫⁻ p,({p:FourMomentum|p.1<‖p.2‖}).indicator (fun _=>1) p ∂μ)=_
    rw [lintegral_indicator hs]
    simp
  have hm:=lintegral_iSup (μ:=μ) hmeas actualFutureBump_mono
  rw [hsup] at hm
  simp_rw [he,iSup_const] at hm
  exact hm
#print axioms XuGap.actualSelectedCompactMeasure_future
end XuGap
