import XuGap.OriginalNativeRawLinkMarginal944

/-! The actual old normalized raw bond law with complex effective
coefficient z = alpha * beta. The native real law parameter is
z.re, NOT the nominal running center or Re beta unless alpha=1.
All factors on exactly the same physical predictor and Haar
coordinates. The strip lower bound on the actual complex
normalizer is a separate original analytical source. -/
namespace XuGap
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
noncomputable section

def actualOldComplexBondRaw432 (z:ℂ)(u:SU2):ℂ:=
  Complex.exp (-z*(originalNativeBondPrice944 u:ℂ))

def actualOldComplexBondZ432 (z:ℂ):ℂ:=
  ∫ u:SU2,actualOldComplexBondRaw432 z u ∂gaugeHaar

def actualOldComplexBondDensity432 (z:ℂ)(q v:SU2):ℂ:=
  actualOldComplexBondRaw432 z (v*q⁻¹)/actualOldComplexBondZ432 z

/-- The pointwise modulus is the true REAL density times a
normalization ratio independent of the held predictor and raw
coordinate. This uses no modified raw configuration. -/
theorem actualOldComplexBondRaw_norm432 (z:ℂ)(u:SU2):
    ‖actualOldComplexBondRaw432 z u‖=originalNativeBondRaw944 z.re u:=by
  unfold actualOldComplexBondRaw432 originalNativeBondRaw944
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem actualOldComplexBondDensity_norm432 (z:ℂ)(hz:0≤z.re)
    (q v:SU2):
    ‖actualOldComplexBondDensity432 z q v‖=
      (originalNativeBondZ944 z.re/‖actualOldComplexBondZ432 z‖)*
        originalNativeBondDensity944 z.re q v:=by
  have hpos:0<originalNativeBondZ944 z.re:=originalNativeBondZPositive944 z.re hz
  rw [actualOldComplexBondDensity432,norm_div,actualOldComplexBondRaw_norm432]
  unfold originalNativeBondDensity944
  by_cases h:‖actualOldComplexBondZ432 z‖=0
  · simp [h]
  · field_simp [h,hpos.ne']

theorem actualOldComplexBondUnit432 (z:ℂ)(hz:actualOldComplexBondZ432 z≠0)
    (q:SU2):
    (∫ v:SU2,actualOldComplexBondDensity432 z q v ∂gaugeHaar)=1:=by
  unfold actualOldComplexBondDensity432
  rw [integral_div]
  have he:∀ v:SU2,actualOldComplexBondRaw432 z (v*q⁻¹)=
      actualOldComplexBondRaw432 z (q⁻¹*v):=by
    intro v
    unfold actualOldComplexBondRaw432
    rw [originalNativeBondPriceCyclic944]
  simp_rw [he]
  rw [integral_mul_left_eq_self]
  exact div_self hz

variable {K:Type*}[Fintype K]

def actualOldComplexRawRoster432 (z:ℂ)(Q V:K→SU2):ℂ:=
  ∏ k:K,actualOldComplexBondDensity432 z (Q k) (V k)

def actualOldComplexRawRatio432 (z:ℂ)(Q V:K→SU2):ℂ:=
  ∏ k:K,actualOldComplexBondDensity432 z (Q k) (V k)/
    (originalNativeBondDensity944 z.re (Q k) (V k):ℂ)

/-- Exact retained roster change of density inside the complete
observer of the existing positive real native read. No separate
factor per path or per output component. -/
theorem actualOldComplexRawRoster_reweight432
    (z:ℂ)(hz:0≤z.re)(Q V:K→SU2):
    actualOldComplexRawRoster432 z Q V=
      actualOldComplexRawRatio432 z Q V*
        (originalRawRosterDensity944 z.re Q V:ℂ):=by
  unfold actualOldComplexRawRoster432 actualOldComplexRawRatio432 originalRawRosterDensity944
  rw [Complex.ofReal_prod,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  exact (div_mul_cancel₀ _
    (Complex.ofReal_ne_zero.mpr (originalNativeBondDensityPositive944 z.re hz (Q k) (V k)).ne')).symm

theorem actualOldComplexRawRoster_norm432
    (z:ℂ)(hz:0≤z.re)(Q V:K→SU2):
    ‖actualOldComplexRawRoster432 z Q V‖=
      (originalNativeBondZ944 z.re/‖actualOldComplexBondZ432 z‖)^(Fintype.card K)*
        originalRawRosterDensity944 z.re Q V:=by
  unfold actualOldComplexRawRoster432 originalRawRosterDensity944
  rw [norm_prod]
  simp_rw [actualOldComplexBondDensity_norm432 z hz]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

/-- Exact modulus of the actual Radon–Nikodym factor on the
retained raw roster; dependence on Q/V cancels. -/
theorem actualOldComplexRawRatio_norm432
    (z:ℂ)(hz:0≤z.re)(Q V:K→SU2):
    ‖actualOldComplexRawRatio432 z Q V‖=
      (originalNativeBondZ944 z.re/‖actualOldComplexBondZ432 z‖)^(Fintype.card K):=by
  unfold actualOldComplexRawRatio432
  rw [norm_prod]
  have he:∀k:K,‖actualOldComplexBondDensity432 z (Q k) (V k)/
      (originalNativeBondDensity944 z.re (Q k) (V k):ℂ)‖=
      originalNativeBondZ944 z.re/‖actualOldComplexBondZ432 z‖:=by
    intro k
    have hp:=originalNativeBondDensityPositive944 z.re hz (Q k) (V k)
    rw [norm_div,actualOldComplexBondDensity_norm432 z hz,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact mul_div_cancel_right₀ _ hp.ne'
  simp_rw [he]
  rw [Finset.prod_const,Finset.card_univ]

/-- Nonzero strip supplied by original normalized bond-noise
estimate, not by a physical correlator. Every unqueried link
integrates out to 1. -/
theorem actualOldComplexRawRoster_unit432
    (z:ℂ)(hz:actualOldComplexBondZ432 z≠0)(Q:K→SU2):
    (∫ V:K→SU2,actualOldComplexRawRoster432 z Q V
      ∂(Measure.pi fun _ :K=>gaugeHaar))=1:=by
  letI:MeasureSpace SU2:={toMeasurableSpace:=inferInstance,volume:=gaugeHaar}
  letI:IsProbabilityMeasure (volume:Measure SU2):=by
    change IsProbabilityMeasure gaugeHaar
    infer_instance
  unfold actualOldComplexRawRoster432
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f:=fun k v=>actualOldComplexBondDensity432 z (Q k) v)]
  change (∏ k:K,∫ v:SU2,actualOldComplexBondDensity432 z (Q k) v ∂gaugeHaar)=1
  simp only [actualOldComplexBondUnit432 z hz,Finset.prod_const_one]

variable {I J:Type*}[Fintype I][Fintype J]

theorem actualOldComplexRawRoster_split432
    (z:ℂ)(Q V:I⊕J→SU2):
    actualOldComplexRawRoster432 z Q V=
      actualOldComplexRawRoster432 z (Q∘Sum.inl) (V∘Sum.inl)*
      actualOldComplexRawRoster432 z (Q∘Sum.inr) (V∘Sum.inr):=by
  unfold actualOldComplexRawRoster432
  rw [Fintype.prod_sum_type]
  rfl

/-- Fixed true retained query observer. Integrate omitted
normalized complex bonds before invoking the actual local
repair/tree reference. -/
theorem actualOldComplexRawRoster_fiber432
    (z:ℂ)(hz:actualOldComplexBondZ432 z≠0)(Q:I⊕J→SU2)
    (f:(I→SU2)→ℂ)(V:I→SU2):
    (∫ W:J→SU2,f V*actualOldComplexRawRoster432 z Q (Sum.elim V W)
      ∂(Measure.pi fun _ :J=>gaugeHaar))=
      f V*actualOldComplexRawRoster432 z (Q∘Sum.inl) V:=by
  have he (W:J→SU2):
      actualOldComplexRawRoster432 z Q (Sum.elim V W)=
      actualOldComplexRawRoster432 z (Q∘Sum.inl) V*
      actualOldComplexRawRoster432 z (Q∘Sum.inr) W:=by
    exact actualOldComplexRawRoster_split432 z Q (Sum.elim V W)
  simp_rw [he,←mul_assoc]
  rw [integral_const_mul,actualOldComplexRawRoster_unit432 z hz]
  simp

end
end XuGap
