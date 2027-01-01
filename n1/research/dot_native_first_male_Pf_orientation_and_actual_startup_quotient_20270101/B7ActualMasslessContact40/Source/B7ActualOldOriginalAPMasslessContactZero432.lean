import B7ActualOldOriginalAPVacDetEndpoint432
import B7ActualOldOriginalAPMasslessSaturatedZero432
import B7ActualOldOriginalAPPlusContact432

/-! Original contact-subtracted plus-site is undivided. It vanishes at
massless admitted U when the actual overlap is invertible, or has at
least four zero modes. The two-zero-mode source stays open. This is
old physical source only, not the author's doubled theory. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2VacuumSign XuGap.ActualU2GWAlgebra XuGap.ActualU2AdmittedSkew
open LatticeGap Recon.Flux
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n:ℕ}[NeZero n]

def oldPlusContact (a:ℝ)(x:Site n):Obs n:=plusSite a x-(((1/2:ℂ)*(plusScale a)^2)*6) • 1

theorem actual_A_massless_kernel_vac_zero (U:Config n)(β:ℝ)(h:gaugeDensity β U≠0)
    (hk:4≤Module.finrank ℂ (LinearMap.ker (overlap U).mulVecLin)):
    vacuum U 0=0:=by
  have hd:=actual_massless_kernel_det_bound (overlap U) (massive U 0) 0 4 (by norm_num) (by norm_num) rfl
    (actual_massive_convex_norm _ (actual_A_overlap_norm_le_one β U h) 0 (by norm_num) (by norm_num)) hk
  have hz:‖(massive U 0).det‖=0:=le_antisymm (by simpa using hd) (norm_nonneg _)
  have hp:=actual_A_massless_vacuum_norm_sq_det U β h
  rw [hz,mul_zero] at hp
  apply norm_eq_zero.mp
  by_contra hn
  exact (pow_ne_zero 2 hn) hp

theorem actual_P_massless_kernel_vac_zero (U:Config n)(β:ℝ)(h:Magnetic.gaugeDensity β U≠0)
    (hk:4≤Module.finrank ℂ (LinearMap.ker (Magnetic.overlap U).mulVecLin)):
    Magnetic.berezin U 0 1=0:=by
  have hd:=actual_massless_kernel_det_bound (Magnetic.overlap U) (Magnetic.massive U 0) 0 4 (by norm_num) (by norm_num) rfl
    (actual_massive_convex_norm _ (actual_P_overlap_norm_le_one β U h) 0 (by norm_num) (by norm_num)) hk
  have hz:‖(Magnetic.massive U 0).det‖=0:=le_antisymm (by simpa using hd) (norm_nonneg _)
  have hp:=actual_P_massless_vacuum_norm_sq_det U β h
  rw [hz,mul_zero] at hp
  apply norm_eq_zero.mp
  by_contra hn
  exact (pow_ne_zero 2 hn) hp

theorem actual_A_berezin_one (U:Config n)(m:ℝ):berezin U m 1=vacuum U m:=by
  rw [←LatticeDag.Exchange.mon_nil,LatticeDag.Exchange.berezin_mon]
  exact fieldWord_empty U m

theorem actual_A_four_kernel_contact_zero (g:Geometry)(β a:ℝ)(U:Config g.n)(x:Site g.n)
    (h:gaugeDensity β U≠0)(hk:4≤Module.finrank ℂ (LinearMap.ker (overlap U).mulVecLin)):
    berezin U 0 (oldPlusContact a x)=0:=by
  unfold oldPlusContact plusSite
  simp only [map_sub,map_smul,map_sum,smul_eq_mul,actual_A_berezin_one,actual_A_berezin_two_basis]
  simp [actual_A_massless_kernel_vac_zero U β h hk,actual_A_four_kernel_twoWord_zero g β U _ _ h hk]

theorem actual_P_four_kernel_contact_zero (g:Geometry)(β a:ℝ)(U:Config g.n)(x:Site g.n)
    (h:Magnetic.gaugeDensity β U≠0)(hk:4≤Module.finrank ℂ (LinearMap.ker (Magnetic.overlap U).mulVecLin)):
    Magnetic.berezin U 0 (oldPlusContact a x)=0:=by
  have hz:=actual_P_massless_kernel_vac_zero U β h hk
  unfold oldPlusContact plusSite
  simp only [map_sub,map_smul,map_sum,smul_eq_mul,actual_P_berezin_two_basis]
  simp [hz,actual_P_four_kernel_twoWord_zero g β U _ _ h hk]

theorem actual_A_contact_zero_unit (g:Geometry)(β a:ℝ)(U:Config g.n)(x:Site g.n)
    (h:gaugeDensity β U≠0)(hu:IsUnit (overlap U)):
    berezin U 0 (oldPlusContact a x)=0:=by
  have hM:IsUnit (massive U 0):=by simpa [massive] using hu
  have hC:IsUnit (majoranaMatrix U 0):=actual_charge_isUnit.mul hM
  have hs:=actual_majorana_skew β U h 0
  have hv:vacuum U 0≠0:=XuGap.ActualU2EndpointBridge.massless_vacuum_nonzero_of_overlap_unit g β U h hu
  have hw (i j:Slot g.n):fieldWord U 0 2 ![basisField j,basisField i]/vacuum U 0=
      (majoranaMatrix U 0)⁻¹ i j:=by
    unfold fieldWord
    rw [actual_ordered_fieldWord_two _ hs hC,actual_basis_dot]
    exact mul_div_cancel_right₀ _ hv
  have htrace:localPlusTrace (massive U 0)⁻¹ x=6:=by
    have hc:=actual_inverse_energy_circle (massive U 0) 0 hM
      (actual_massive_circle_generic _ 0 (actual_overlap_circle β U h))
    have hg:=actual_inverse_gamma _ hM (massive_star β U h 0)
    simpa using actual_plus_trace_contact_generic _ 0 x (by norm_num) hg hc
  have hratio:berezin U 0 (plusSite a x)/vacuum U 0=((1/2:ℂ)*(plusScale a)^2)*6:=by
    simp only [plusSite,map_smul,map_sum,smul_eq_mul,actual_A_berezin_two_basis,mul_div_assoc,Finset.sum_div,hw,majoranaMatrix]
    rw [actual_plus_inverse_trace,htrace]
  have he:berezin U 0 (plusSite a x)=((1/2:ℂ)*(plusScale a)^2*6)*vacuum U 0:=(div_eq_iff hv).mp hratio
  simp [oldPlusContact,actual_A_berezin_one,he,smul_eq_mul]

theorem actual_P_contact_zero_unit (g:Geometry)(β a:ℝ)(U:Config g.n)(x:Site g.n)
    (h:Magnetic.gaugeDensity β U≠0)(hu:IsUnit (Magnetic.overlap U)):
    Magnetic.berezin U 0 (oldPlusContact a x)=0:=by
  have hM:IsUnit (Magnetic.massive U 0):=by simpa [Magnetic.massive] using hu
  have hC:IsUnit (Magnetic.majorana U 0):=actual_charge_isUnit.mul hM
  have hs:=MagneticVacuum.skew_at h 0
  have hv:Magnetic.berezin U 0 1≠0:=by
    rw [actual_P_empty_eq_vac];exact MagneticVacuum.vacuum_ne_of_unit g β U h hu
  have hw (i j:Slot g.n):Magnetic.fieldWord U 0 2 ![basisField j,basisField i]/Magnetic.berezin U 0 1=
      (Magnetic.majorana U 0)⁻¹ i j:=by
    unfold Magnetic.fieldWord
    rw [actual_ordered_fieldWord_two _ hs hC,actual_basis_dot]
    rw [actual_P_empty_eq_vac] at hv ⊢
    exact mul_div_cancel_right₀ _ hv
  have htrace:localPlusTrace (Magnetic.massive U 0)⁻¹ x=6:=by
    have hc:=actual_inverse_energy_circle (Magnetic.massive U 0) 0 hM
      (actual_massive_circle_generic _ 0 (actual_P_overlap_circle U β h))
    have hg:=actual_inverse_gamma _ hM (actual_P_massive_gamma U β 0 h)
    simpa using actual_plus_trace_contact_generic _ 0 x (by norm_num) hg hc
  have hratio:Magnetic.berezin U 0 (plusSite a x)/Magnetic.berezin U 0 1=((1/2:ℂ)*(plusScale a)^2)*6:=by
    simp only [plusSite,map_smul,map_sum,smul_eq_mul,actual_P_berezin_two_basis,mul_div_assoc,Finset.sum_div,hw,Magnetic.majorana]
    rw [actual_plus_inverse_trace,htrace]
  have he:Magnetic.berezin U 0 (plusSite a x)=((1/2:ℂ)*(plusScale a)^2*6)*Magnetic.berezin U 0 1:=(div_eq_iff hv).mp hratio
  simp [oldPlusContact,he,smul_eq_mul]
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_four_kernel_contact_zero
#print axioms B7ActualOldOriginalObsGauge.actual_P_four_kernel_contact_zero
#print axioms B7ActualOldOriginalObsGauge.actual_A_contact_zero_unit
#print axioms B7ActualOldOriginalObsGauge.actual_P_contact_zero_unit
