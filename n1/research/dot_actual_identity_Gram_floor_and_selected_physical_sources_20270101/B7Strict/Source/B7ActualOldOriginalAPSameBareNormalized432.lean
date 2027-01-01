import B7ActualOldOriginalAPCommonAdmissionPositive432

/-! Actual restricted common admission normalization is positive under
either chosen original bare gauge weight, so same-law normalized local
estimate no longer has a normalization callback. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap MeasureTheory
variable {n:ℕ}[NeZero n]

theorem actual_A_bare_sameLaw_normalized (β m:ℝ)(R:ℕ)(i j:Slot n)
    (h:InteriorMargin (2*R) i.1):
    ‖(∫ U in commonAdmission β,(gaugeDensity β U:ℂ)*
      (majoranaMatrix U m i j-Magnetic.majorana U m i j) ∂linkMeasure n)/
      Complex.ofReal (∫ U in commonAdmission β,gaugeDensity β U ∂linkMeasure n)‖≤512 * |1-m| * qBound^R:=by
  have hZ:=actual_A_commonAdmission_mass_pos (n:=n) β
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hZ,div_le_iff₀ hZ]
  exact actual_A_sameLaw_commonSupport_integral β m R i j h

theorem actual_P_bare_sameLaw_normalized (β m:ℝ)(R:ℕ)(i j:Slot n)
    (h:InteriorMargin (2*R) i.1):
    ‖(∫ U in commonAdmission β,(Magnetic.gaugeDensity β U:ℂ)*
      (majoranaMatrix U m i j-Magnetic.majorana U m i j) ∂linkMeasure n)/
      Complex.ofReal (∫ U in commonAdmission β,Magnetic.gaugeDensity β U ∂linkMeasure n)‖≤512 * |1-m| * qBound^R:=by
  have hZ:=actual_P_commonAdmission_mass_pos (n:=n) β
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hZ,div_le_iff₀ hZ]
  exact actual_P_sameLaw_commonSupport_integral β m R i j h

theorem actual_A_absVac_sameLaw_normalized_of_reference (β m:ℝ)(R:ℕ)(i j:Slot n)
    (h:InteriorMargin (2*R) i.1)(href:vacuum (identityRaw n) m≠0):
    ‖(∫ U in commonAdmission β,(AvacAbs β m U:ℂ)*(majoranaMatrix U m i j-Magnetic.majorana U m i j) ∂linkMeasure n)/
      Complex.ofReal (∫ U in commonAdmission β,AvacAbs β m U ∂linkMeasure n)‖≤512 * |1-m| * qBound^R:=
  actual_A_absVacuum_sameLaw_normalized β m R i j h (actual_A_absVac_commonAdmission_mass_pos β m href)

theorem actual_P_absVac_sameLaw_normalized_of_reference (β m:ℝ)(R:ℕ)(i j:Slot n)
    (h:InteriorMargin (2*R) i.1)(href:Magnetic.berezin (identityRaw n) m 1≠0):
    ‖(∫ U in commonAdmission β,(PvacAbs β m U:ℂ)*(majoranaMatrix U m i j-Magnetic.majorana U m i j) ∂linkMeasure n)/
      Complex.ofReal (∫ U in commonAdmission β,PvacAbs β m U ∂linkMeasure n)‖≤512 * |1-m| * qBound^R:=
  actual_P_absVacuum_sameLaw_normalized β m R i j h (actual_P_absVac_commonAdmission_mass_pos β m href)

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_bare_sameLaw_normalized
#print axioms B7ActualOldOriginalObsGauge.actual_P_bare_sameLaw_normalized
#print axioms B7ActualOldOriginalObsGauge.actual_A_absVac_sameLaw_normalized_of_reference
#print axioms B7ActualOldOriginalObsGauge.actual_P_absVac_sameLaw_normalized_of_reference
