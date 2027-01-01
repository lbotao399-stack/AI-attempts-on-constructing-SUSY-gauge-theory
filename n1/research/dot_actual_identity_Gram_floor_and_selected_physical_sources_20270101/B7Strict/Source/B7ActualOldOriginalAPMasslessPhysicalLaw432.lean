import B7ActualOldOriginalAPPositivePhysicalLaw432
import MagneticVacuum.Endpoint
import MagneticVacuum.Inverse

/-! At m=0 the original A and magnetic P use their independently proved
actual flat-overlap invertibility, then exact original Pfaffian congruence.
The massless physical weight sign is inherited from positive-mass continuity. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap MeasureTheory
open XuGap.ActualU2ChargeOrientation XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianReal
open XuGap.ActualU2EndpointBridge Recon.Flux LatticeDag.Exchange
open scoped Matrix

theorem actual_A_massless_vacuum_ref_nonzero (g:Geometry)(β:ℝ):vacuum (identityRaw g.n) 0≠0:=by
  apply massless_vacuum_nonzero_of_overlap_unit g β _ (actual_A_identityDensity_pos β).ne'
  exact XuGap.ActualU2FlatInvertibility.flat_overlap_unit g β

theorem actual_P_massless_vacuum_ref_nonzero (g:Geometry)(β:ℝ):Magnetic.berezin (identityRaw g.n) 0 1≠0:=by
  rw [actual_P_empty_eq_vac]
  apply MagneticVacuum.vacuum_ne_of_unit g β _ (actual_P_identityDensity_pos β).ne'
  exact MagneticVacuum.flat_overlap_unit g

theorem actual_P_pointwise_massless_nonnegative (g:Geometry)(β:ℝ)(U:Config g.n)
    (h:Magnetic.gaugeDensity β U≠0):0≤(Magnetic.berezin U 0 1).re:=by
  let f:ℝ→ℝ:=fun m=>(vac U m).re
  have hf:Continuous f:=Complex.continuous_re.comp (vac_continuous U)
  have hs:Set.Ioc (0:ℝ) 1 ⊆ f ⁻¹' Set.Ici 0:=by
    intro m hm
    have hp:=actual_P_pointwise_massive_positive g β m U h hm.1 hm.2
    rw [actual_P_empty_eq_vac] at hp
    exact hp.le
  have h0:(0:ℝ)∈closure (Set.Ioc (0:ℝ) 1):=by rw [closure_Ioc (by norm_num : (0:ℝ)≠1)];norm_num
  have hz:0≤f 0:=closure_minimal hs (isClosed_Ici.preimage hf) h0
  rw [actual_P_empty_eq_vac];exact hz

theorem actual_A_massless_physicalWeight_eq_abs (g:Geometry)(β:ℝ)(U:Config g.n):
    (gaugeDensity β U:ℂ)*vacuum U 0=(AvacAbs β 0 U:ℂ):=by
  by_cases h:gaugeDensity β U=0
  · simp [AvacAbs,h]
  · have hp:=actual_pointwise_massless_nonnegative g β U h
    have hi:=vacuum_im_zero β U h 0
    have he:vacuum U 0=((vacuum U 0).re:ℂ):=Complex.ext rfl (by simpa using hi)
    unfold AvacAbs
    rw [he,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (actual_A_gaugeDensity_nonneg β U) hp)]

theorem actual_P_massless_physicalWeight_eq_abs (g:Geometry)(β:ℝ)(U:Config g.n):
    (Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U 0 1=(PvacAbs β 0 U:ℂ):=by
  by_cases h:Magnetic.gaugeDensity β U=0
  · simp [PvacAbs,h]
  · have hp:=actual_P_pointwise_massless_nonnegative g β U h
    have hi:(Magnetic.berezin U 0 1).im=0:=by rw [actual_P_empty_eq_vac];exact vac_im h 0
    have he:Magnetic.berezin U 0 1=((Magnetic.berezin U 0 1).re:ℂ):=Complex.ext rfl (by simpa using hi)
    unfold PvacAbs
    rw [he,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (actual_P_gaugeDensity_nonneg β U) hp)]

theorem actual_A_massless_physical_sameLaw_normalized (g:Geometry)(β:ℝ)(R:ℕ)(i j:Slot g.n)
    (h:InteriorMargin (2*R) i.1):
    ‖(∫ U in commonAdmission β,((gaugeDensity β U:ℂ)*vacuum U 0)*(majoranaMatrix U 0 i j-Magnetic.majorana U 0 i j) ∂linkMeasure g.n)/
      (∫ U in commonAdmission β,(gaugeDensity β U:ℂ)*vacuum U 0 ∂linkMeasure g.n)‖≤512 * qBound^R:=by
  simp_rw [actual_A_massless_physicalWeight_eq_abs g β]
  rw [integral_complex_ofReal]
  simpa using actual_A_absVac_sameLaw_normalized_of_reference β 0 R i j h (actual_A_massless_vacuum_ref_nonzero g β)

theorem actual_P_massless_physical_sameLaw_normalized (g:Geometry)(β:ℝ)(R:ℕ)(i j:Slot g.n)
    (h:InteriorMargin (2*R) i.1):
    ‖(∫ U in commonAdmission β,((Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U 0 1)*(majoranaMatrix U 0 i j-Magnetic.majorana U 0 i j) ∂linkMeasure g.n)/
      (∫ U in commonAdmission β,(Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U 0 1 ∂linkMeasure g.n)‖≤512 * qBound^R:=by
  simp_rw [actual_P_massless_physicalWeight_eq_abs g β]
  rw [integral_complex_ofReal]
  simpa using actual_P_absVac_sameLaw_normalized_of_reference β 0 R i j h (actual_P_massless_vacuum_ref_nonzero g β)
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_massless_vacuum_ref_nonzero
#print axioms B7ActualOldOriginalObsGauge.actual_P_massless_vacuum_ref_nonzero
#print axioms B7ActualOldOriginalObsGauge.actual_P_pointwise_massless_nonnegative
#print axioms B7ActualOldOriginalObsGauge.actual_A_massless_physical_sameLaw_normalized
#print axioms B7ActualOldOriginalObsGauge.actual_P_massless_physical_sameLaw_normalized
