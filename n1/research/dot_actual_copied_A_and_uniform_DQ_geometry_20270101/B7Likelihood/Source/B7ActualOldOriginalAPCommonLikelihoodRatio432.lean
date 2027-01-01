import B7ActualOldOriginalAPActualSupportDefect432

/-! Original positive-mass common-support likelihood ratio. Zero seams
or dropped supports are never divided: the exact discarded-probability
terms are handled by the preceding full decomposition. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2ChargeOrientation LatticeGap MeasureTheory

theorem actual_A_law_pos_onAdmission (g:Geometry)(β m:ℝ)(U:Config g.n)
    (hm:0<m)(hm1:m≤1)(h:gaugeDensity β U≠0):0<Alaw β m U:=by
  have hv:vacuum U m≠0:=by
    have hp:=actual_pointwise_massive_positive g β U h m hm hm1
    intro hz;rw [hz,Complex.zero_re] at hp;exact (lt_irrefl _ hp)
  unfold Alaw AvacAbs
  apply div_pos (norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr h) hv))
  exact actual_A_Z_pos g β m hm.le hm1

theorem actual_P_law_pos_onAdmission (g:Geometry)(β m:ℝ)(U:Config g.n)
    (hm:0<m)(hm1:m≤1)(h:Magnetic.gaugeDensity β U≠0):0<Plaw β m U:=by
  have hv:Magnetic.berezin U m 1≠0:=by
    have hp:=actual_P_pointwise_massive_positive g β m U h hm hm1
    intro hz;rw [hz,Complex.zero_re] at hp;exact (lt_irrefl _ hp)
  unfold Plaw PvacAbs
  apply div_pos (norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr h) hv))
  exact actual_P_Z_pos g β m hm.le hm1

theorem actual_commonGaugeBulk_ne_zero (g:Geometry)(β:ℝ)(U:Config g.n)(h:U∈commonAdmission β):commonGaugeBulk β U≠0:=by
  intro he
  exact h.1 (by rw [actual_A_gaugeDensity_factor,he,zero_mul])

theorem actual_positiveMass_common_likelihood_seamRatio (g:Geometry)(β m:ℝ)(U:Config g.n)
    (hm:0<m)(hm1:m≤1)(h:U∈commonAdmission β):
    Alaw β m U/Plaw β m U=AlawSeam β m U/PlawSeam β m U:=by
  rw [actual_A_law_exact_seamFactor,actual_P_law_exact_seamFactor,mul_div_mul_left _ _ (actual_commonGaugeBulk_ne_zero g β U h)]

theorem actual_positiveMass_common_likelihood_density (g:Geometry)(β m:ℝ)(U:Config g.n)
    (hm:0<m)(hm1:m≤1)(h:U∈commonAdmission β):
    |Alaw β m U-Plaw β m U|=Plaw β m U* |AlawSeam β m U/PlawSeam β m U-1|:=by
  rw [←actual_positiveMass_common_likelihood_seamRatio g β m U hm hm1 h]
  have hp:=actual_P_law_pos_onAdmission g β m U hm hm1 h.2
  have hh:Alaw β m U-Plaw β m U=Plaw β m U*(Alaw β m U/Plaw β m U-1):=by field_simp [hp.ne']
  rw [hh,abs_mul,abs_of_nonneg hp.le]

theorem actual_positiveMass_common_likelihood_integral (g:Geometry)(β m:ℝ)
    (hm:0<m)(hm1:m≤1):
    (∫U in commonAdmission β,|Alaw β m U-Plaw β m U| ∂linkMeasure g.n)=
    ∫U in commonAdmission β,Plaw β m U* |AlawSeam β m U/PlawSeam β m U-1| ∂linkMeasure g.n:=by
  exact setIntegral_congr_fun (commonAdmission_meas β)
    (fun U hU=>actual_positiveMass_common_likelihood_density g β m U hm hm1 hU)
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_positiveMass_common_likelihood_density
#print axioms B7ActualOldOriginalObsGauge.actual_positiveMass_common_likelihood_integral
