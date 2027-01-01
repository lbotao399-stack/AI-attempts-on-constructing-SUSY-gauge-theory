import B7ActualOldOriginalAPMassiveVacuumNorm432

/-! At 0<m≤1 the literal complex physical weight equals its positive
absolute weight, under each own original A or P measure. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap MeasureTheory
open XuGap.ActualU2ChargeOrientation XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianReal
open Recon.Flux LatticeDag.Exchange XuGap.ActualU1SourceWellDefinedU01
open scoped Matrix

theorem actual_P_empty_eq_vac {n:ℕ}[NeZero n](U:Config n)(m:ℝ):
    Magnetic.berezin U m 1=vac U m:=by
  rw [magnetic_eq]
  exact (berezinOf_mon _ []).trans (by unfold vac pfaffianOrdered;congr 1;funext j;exact j.elim0)

theorem actual_P_pointwise_massive_positive (g:Geometry)(β m:ℝ)(U:Config g.n)
    (h:Magnetic.gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1):0<(Magnetic.berezin U m 1).re:=by
  rw [actual_P_empty_eq_vac]
  have hc:=actual_reference_charge_positive g
  have hcn:pfaffianOrdered (slotCount g.n) (orderedMatrix (charge (n:=g.n)))≠0:=by
    intro h; rw [h,Complex.zero_re] at hc; exact (lt_irrefl _ hc)
  let f:ℝ→ℝ:=fun m=>(vac U m).re
  have hf:Continuous f:=Complex.continuous_re.comp (vac_continuous U)
  have h1:0<f 1:=by simpa [f,vac,Magnetic.majorana,Magnetic.massive] using hc
  exact real_interval_positive f hf h1 (fun s hs hs1 h0=>vac_ne fluxUnitary fluxBilinear h hs hs1 hcn (Complex.ext h0 (vac_im h s))) m hm hm1

theorem actual_A_physicalWeight_eq_abs (g:Geometry)(β m:ℝ)(U:Config g.n)(hm:0<m)(hm1:m≤1):
    (gaugeDensity β U:ℂ)*vacuum U m=(AvacAbs β m U:ℂ):=by
  by_cases h:gaugeDensity β U=0
  · simp [AvacAbs,h]
  · have hp:=actual_pointwise_massive_positive g β U h m hm hm1
    have hi:=vacuum_im_zero β U h m
    have he:vacuum U m=((vacuum U m).re:ℂ):=Complex.ext rfl (by simpa using hi)
    unfold AvacAbs
    rw [he,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (actual_A_gaugeDensity_nonneg β U) hp.le)]

theorem actual_P_physicalWeight_eq_abs (g:Geometry)(β m:ℝ)(U:Config g.n)(hm:0<m)(hm1:m≤1):
    (Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U m 1=(PvacAbs β m U:ℂ):=by
  by_cases h:Magnetic.gaugeDensity β U=0
  · simp [PvacAbs,h]
  · have hp:=actual_P_pointwise_massive_positive g β m U h hm hm1
    have hi:(Magnetic.berezin U m 1).im=0:=by rw [actual_P_empty_eq_vac];exact vac_im h m
    have he:Magnetic.berezin U m 1=((Magnetic.berezin U m 1).re:ℂ):=Complex.ext rfl (by simpa using hi)
    unfold PvacAbs
    rw [he,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (actual_P_gaugeDensity_nonneg β U) hp.le)]

theorem actual_A_positiveMass_physical_sameLaw_normalized (g:Geometry)(β m:ℝ)(R:ℕ)(i j:Slot g.n)
    (hm:0<m)(hm1:m≤1)(h:InteriorMargin (2*R) i.1):
    ‖(∫ U in commonAdmission β,((gaugeDensity β U:ℂ)*vacuum U m)*(majoranaMatrix U m i j-Magnetic.majorana U m i j) ∂linkMeasure g.n)/
      (∫ U in commonAdmission β,(gaugeDensity β U:ℂ)*vacuum U m ∂linkMeasure g.n)‖≤512 * |1-m| * qBound^R:=by
  simp_rw [actual_A_physicalWeight_eq_abs g β m _ hm hm1]
  rw [integral_complex_ofReal]
  exact actual_A_positiveMass_absVac_sameLaw_normalized g β m R i j hm hm1 h

theorem actual_P_positiveMass_physical_sameLaw_normalized (g:Geometry)(β m:ℝ)(R:ℕ)(i j:Slot g.n)
    (hm:0<m)(hm1:m≤1)(h:InteriorMargin (2*R) i.1):
    ‖(∫ U in commonAdmission β,((Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U m 1)*(majoranaMatrix U m i j-Magnetic.majorana U m i j) ∂linkMeasure g.n)/
      (∫ U in commonAdmission β,(Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U m 1 ∂linkMeasure g.n)‖≤512 * |1-m| * qBound^R:=by
  simp_rw [actual_P_physicalWeight_eq_abs g β m _ hm hm1]
  rw [integral_complex_ofReal]
  exact actual_P_positiveMass_absVac_sameLaw_normalized g β m R i j hm hm1 h
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_P_pointwise_massive_positive
#print axioms B7ActualOldOriginalObsGauge.actual_A_physicalWeight_eq_abs
#print axioms B7ActualOldOriginalObsGauge.actual_P_physicalWeight_eq_abs
#print axioms B7ActualOldOriginalObsGauge.actual_A_positiveMass_physical_sameLaw_normalized
#print axioms B7ActualOldOriginalObsGauge.actual_P_positiveMass_physical_sameLaw_normalized
