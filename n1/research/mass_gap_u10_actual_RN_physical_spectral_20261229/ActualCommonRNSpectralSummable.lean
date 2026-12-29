import XuGap.ActualCommonRNPrimitiveRoster
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal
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
/-- Actual H summability transfers to the same central RN fiber norms.
This is used for a single common strong subsequence of spectral
approximants on every true countable roster vector. -/
theorem actualRNSummableDensity_ae (v:ℕ→H)
    (hv:Summable (fun n=>‖v n‖^2)):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      Tendsto (fun n=>actualCommonCentralRN p P (v n) l) atTop (𝓝 0):=by
  let μ:=actualCommonCenterMeasure p P
  let g:=fun n=> (actualCommonCentralVectorMeasure p P (v n)).rnDeriv μ
  letI:=actualCommonCenterMeasure_probability p P
  have hg:∀ n,Measurable (g n):=fun n=>Measure.measurable_rnDeriv _ _
  have hgRead:∀ n,∫⁻ l,g n l ∂μ=ENNReal.ofReal (‖v n‖^2):=by
    intro n
    letI:=actualCommonCentralVectorMeasure_finite p P (v n)
    dsimp only [g]
    rw [Measure.lintegral_rnDeriv (actualCommonCentralVectorMeasure_ac p P hDense hGround hTrans (v n)),
      actualCommonCentralVectorMeasure_apply _ _ _ _ MeasurableSet.univ,P.one]
    rfl
  have hh:(∫⁻ l,∑' n,g n l ∂μ)≠∞:=by
    rw [lintegral_tsum (fun n=>(hg n).aemeasurable)]
    simp only [hgRead]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>sq_nonneg _) hv]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hg) hh] with l hl
  have ht:=ENNReal.tendsto_atTop_zero_of_tsum_ne_top hl.ne
  have ht' := (ENNReal.tendsto_toReal (a:=0) (by simp)).comp ht
  simpa [actualCommonCentralRN,g,μ,Function.comp_def] using ht'

#print axioms XuGap.actualRNSummableDensity_ae
end XuGap
