import B7ActualOldOriginalAPSameBareNormalized432
import B7ActualOriginalMagneticMassiveVac432

/-! Actual original A/P on the positive mass tube, with exact charge orientation
on the true finite even geometry; no external denominator callback. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap MeasureTheory
open XuGap.ActualU2ChargeOrientation Recon.Flux LatticeDag.Exchange
open XuGap.ActualU1SourceWellDefinedU01
open scoped Matrix

theorem actual_A_massive_vacuum_ref_nonzero (g:Geometry)(β m:ℝ)
    (hm:0<m)(hm1:m≤1):vacuum (identityRaw g.n) m≠0:=by
  have hp:=actual_pointwise_massive_positive g β (identityRaw g.n)
    (actual_A_identityDensity_pos β).ne' m hm hm1
  intro h; rw [h,Complex.zero_re] at hp; exact (lt_irrefl _ hp)

theorem actual_P_massive_vacuum_ref_nonzero (g:Geometry)(β m:ℝ)
    (hm:0<m)(hm1:m≤1):Magnetic.berezin (identityRaw g.n) m 1≠0:=by
  have hc:=actual_reference_charge_positive g
  have hcn:pfaffianOrdered (slotCount g.n) (orderedMatrix (charge (n:=g.n)))≠0:=by
    intro h; rw [h,Complex.zero_re] at hc; exact (lt_irrefl _ hc)
  have hv:=vac_ne fluxUnitary fluxBilinear (actual_P_identityDensity_pos (n:=g.n) β).ne' hm hm1 hcn
  rw [magnetic_eq]
  have he:berezinOf (Magnetic.majorana (identityRaw g.n) m) 1=vac (identityRaw g.n) m:=by
    rw [←mon_nil,berezinOf_mon]
    unfold vac pfaffianOrdered
    congr 1
    funext j; exact j.elim0
  rw [he]; exact hv

theorem actual_A_positiveMass_absVac_sameLaw_normalized (g:Geometry)(β m:ℝ)(R:ℕ)(i j:Slot g.n)
    (hm:0<m)(hm1:m≤1)(h:InteriorMargin (2*R) i.1):
    ‖(∫ U in commonAdmission β,(AvacAbs β m U:ℂ)*(majoranaMatrix U m i j-Magnetic.majorana U m i j) ∂linkMeasure g.n)/
      Complex.ofReal (∫ U in commonAdmission β,AvacAbs β m U ∂linkMeasure g.n)‖≤512 * |1-m| * qBound^R:=
  actual_A_absVac_sameLaw_normalized_of_reference β m R i j h (actual_A_massive_vacuum_ref_nonzero g β m hm hm1)

theorem actual_P_positiveMass_absVac_sameLaw_normalized (g:Geometry)(β m:ℝ)(R:ℕ)(i j:Slot g.n)
    (hm:0<m)(hm1:m≤1)(h:InteriorMargin (2*R) i.1):
    ‖(∫ U in commonAdmission β,(PvacAbs β m U:ℂ)*(majoranaMatrix U m i j-Magnetic.majorana U m i j) ∂linkMeasure g.n)/
      Complex.ofReal (∫ U in commonAdmission β,PvacAbs β m U ∂linkMeasure g.n)‖≤512 * |1-m| * qBound^R:=
  actual_P_absVac_sameLaw_normalized_of_reference β m R i j h (actual_P_massive_vacuum_ref_nonzero g β m hm hm1)
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_massive_vacuum_ref_nonzero
#print axioms B7ActualOldOriginalObsGauge.actual_P_massive_vacuum_ref_nonzero
#print axioms B7ActualOldOriginalObsGauge.actual_A_positiveMass_absVac_sameLaw_normalized
#print axioms B7ActualOldOriginalObsGauge.actual_P_positiveMass_absVac_sameLaw_normalized
