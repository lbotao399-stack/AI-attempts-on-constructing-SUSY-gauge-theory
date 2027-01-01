import B7ActualOldOriginalAPLikelihoodSeamFactor432

/-! Exact actual support loss identity. Both own probabilities integrated
on the same actual common gauge admission; neither is silently discarded. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap MeasureTheory
variable {n:ℕ}[NeZero n]

theorem actual_outside_common_likelihood (g:Geometry)(β m:ℝ)(U:Config g.n)
    (hm:0≤m)(hm1:m≤1)(h:U∉commonAdmission β):
    |Alaw β m U-Plaw β m U|=Alaw β m U+Plaw β m U:=by
  have ha:=Alaw_nonneg g β m U hm hm1
  have hp:=Plaw_nonneg g β m U hm hm1
  by_cases hA:gaugeDensity β U=0
  · rw [Alaw_zero_of_outside β m U hA,zero_sub,abs_neg,abs_of_nonneg hp,zero_add]
  · have hP:Magnetic.gaugeDensity β U=0:=not_not.mp (fun hn=>h ⟨hA,hn⟩)
    rw [Plaw_zero_of_outside β m U hP,sub_zero,abs_of_nonneg ha,add_zero]

theorem actual_AP_likelihood_support_decomposition (g:Geometry)(β m:ℝ)(hm:0≤m)(hm1:m≤1):
    (∫ U,|Alaw β m U-Plaw β m U| ∂linkMeasure g.n)=
    (∫ U in commonAdmission β,|Alaw β m U-Plaw β m U| ∂linkMeasure g.n)+
    (∫ U in (commonAdmission β)ᶜ,Alaw β m U ∂linkMeasure g.n)+
    (∫ U in (commonAdmission β)ᶜ,Plaw β m U ∂linkMeasure g.n):=by
  letI:IsFiniteMeasure (linkMeasure g.n):=by unfold linkMeasure;infer_instance
  have hiA:Integrable (Alaw (n:=g.n) β m) (linkMeasure g.n):=(Alaw_continuous β m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiP:Integrable (Plaw (n:=g.n) β m) (linkMeasure g.n):=(Plaw_continuous β m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiD:Integrable (fun U:Config g.n=>|Alaw β m U-Plaw β m U|) (linkMeasure g.n):=(hiA.sub hiP).abs
  have hS:MeasurableSet (commonAdmission (n:=g.n) β):=commonAdmission_meas β
  rw [←integral_add_compl hS hiD]
  have he:(∫ U in (commonAdmission β)ᶜ,|Alaw β m U-Plaw β m U| ∂linkMeasure g.n)=
      ∫ U in (commonAdmission β)ᶜ,Alaw β m U+Plaw β m U ∂linkMeasure g.n:=
    setIntegral_congr_fun hS.compl (fun U hU=>actual_outside_common_likelihood g β m U hm hm1 hU)
  rw [he,integral_add hiA.restrict hiP.restrict,add_assoc]

theorem actual_A_discarded_probability (g:Geometry)(β m:ℝ)(hm:0≤m)(hm1:m≤1):
    (∫ U in (commonAdmission β)ᶜ,Alaw β m U ∂linkMeasure g.n)=
      1-(∫ U in commonAdmission β,Alaw β m U ∂linkMeasure g.n):=by
  letI:IsFiniteMeasure (linkMeasure g.n):=by unfold linkMeasure;infer_instance
  have hi:Integrable (Alaw (n:=g.n) β m) (linkMeasure g.n):=(Alaw_continuous β m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [setIntegral_compl (commonAdmission_meas β) hi,actual_A_law_integral_one g β m hm hm1]

theorem actual_P_discarded_probability (g:Geometry)(β m:ℝ)(hm:0≤m)(hm1:m≤1):
    (∫ U in (commonAdmission β)ᶜ,Plaw β m U ∂linkMeasure g.n)=
      1-(∫ U in commonAdmission β,Plaw β m U ∂linkMeasure g.n):=by
  letI:IsFiniteMeasure (linkMeasure g.n):=by unfold linkMeasure;infer_instance
  have hi:Integrable (Plaw (n:=g.n) β m) (linkMeasure g.n):=(Plaw_continuous β m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [setIntegral_compl (commonAdmission_meas β) hi,actual_P_law_integral_one g β m hm hm1]
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_likelihood_support_decomposition
#print axioms B7ActualOldOriginalObsGauge.actual_A_discarded_probability
#print axioms B7ActualOldOriginalObsGauge.actual_P_discarded_probability
