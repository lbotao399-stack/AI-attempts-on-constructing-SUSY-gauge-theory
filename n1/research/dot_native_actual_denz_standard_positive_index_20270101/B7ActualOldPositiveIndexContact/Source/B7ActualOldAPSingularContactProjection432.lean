import B7ActualOldMassProjectionContactLimit432
import B7ActualOldAPMassContactSlopeBound432
import B7ActualOldOriginalChiralIndexConditional432

/-! Actual separate original A/P singular contact = first mass
coefficient times true local chiral kernel projection. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra XuGap.ActualU2VacuumSign
open LatticeGap Recon.Flux
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem actual_A_singular_contact_projection (g:Geometry)(β a:ℝ)(U:Config g.n)
    (h:gaugeDensity β U≠0)(hs:¬IsUnit (overlap U)):
    ∃P:Op g.n,P*P=P ∧ LinearMap.range P.mulVecLin=LinearMap.ker (overlap U).mulVecLin ∧
      ∀x:Site g.n,berezin U 0 (oldPlusContact a x)=oldMassVacSlope (overlap U)*((1/2:ℂ)*(plusScale a)^2)*localPlusTrace P x:=by
  obtain ⟨P,hP,hDP,hPD,hU,hr⟩:=normal_kernel_projection_exists (overlap U) (actual_overlap_normal β U h)
  have hv:=actual_A_massless_singular_vac_zero U β h hs
  have hz:oldMassVacComplex (overlap U) 0=0:=by
    simpa only [Complex.ofReal_zero] using (oldMassVac_actual_A U 0).trans hv
  have hm (m:ℝ)(hm:0<m)(hm1:m≤1):IsUnit (oldMassAffine (overlap U) m):=
    (actual_A_massive_inverse β m U h hm hm1).1
  refine ⟨P,hP,hr,?_⟩
  intro x
  have he:=exact_singular_plus_trace_limit (overlap U) P x ((1/2:ℂ)*(plusScale a)^2)
      (fun m=>berezin U m (plusSite a x)) hP hDP hPD hU hm hz (actual_A_plus_mass_continuous U a x) (by
        intro m hmp hm1
        have hh:=actual_A_plus_site_trace g β m a U x h hmp hm1
        have hn:vacuum U m≠0:=by
          have hp:=XuGap.ActualU2ChargeOrientation.actual_pointwise_massive_positive g β U h m hmp hm1
          intro hz0;rw [hz0,Complex.zero_re] at hp;exact (lt_irrefl _ hp)
        rw [oldMassVac_actual_A]
        change berezin U m (plusSite a x)=vacuum U m*((1/2:ℂ)*(plusScale a)^2)*localPlusTrace (massive U m)⁻¹ x
        calc
          _=(((1/2:ℂ)*(plusScale a)^2)*localPlusTrace (massive U m)⁻¹ x)*vacuum U m:=(div_eq_iff hn).mp hh
          _=_:=by ring)
  simpa [oldPlusContact,map_sub,map_smul,actual_A_berezin_one,hv] using he

theorem actual_P_singular_contact_projection (g:Geometry)(β a:ℝ)(U:Config g.n)
    (h:Magnetic.gaugeDensity β U≠0)(hs:¬IsUnit (Magnetic.overlap U)):
    ∃P:Op g.n,P*P=P ∧ LinearMap.range P.mulVecLin=LinearMap.ker (Magnetic.overlap U).mulVecLin ∧
      ∀x:Site g.n,Magnetic.berezin U 0 (oldPlusContact a x)=oldMassVacSlope (Magnetic.overlap U)*((1/2:ℂ)*(plusScale a)^2)*localPlusTrace P x:=by
  obtain ⟨P,hP,hDP,hPD,hU,hr⟩:=normal_kernel_projection_exists (Magnetic.overlap U) (actual_P_overlap_normal U β h)
  have hv:=actual_P_massless_singular_vac_zero U β h hs
  have hz:oldMassVacComplex (Magnetic.overlap U) 0=0:=by
    simpa only [Complex.ofReal_zero] using (oldMassVac_actual_P U 0).trans hv
  have hm (m:ℝ)(hm:0<m)(hm1:m≤1):IsUnit (oldMassAffine (Magnetic.overlap U) m):=
    (actual_P_massive_inverse β m U h hm hm1).1
  refine ⟨P,hP,hr,?_⟩
  intro x
  have he:=exact_singular_plus_trace_limit (Magnetic.overlap U) P x ((1/2:ℂ)*(plusScale a)^2)
      (fun m=>Magnetic.berezin U m (plusSite a x)) hP hDP hPD hU hm hz (actual_P_plus_mass_continuous U a x) (by
        intro m hmp hm1
        have hh:=actual_P_plus_site_trace g β m a U x h hmp hm1
        have hn:Magnetic.berezin U m 1≠0:=by
          have hp:=actual_P_pointwise_massive_positive g β m U h hmp hm1
          intro hz0;rw [hz0,Complex.zero_re] at hp;exact (lt_irrefl _ hp)
        rw [oldMassVac_actual_P]
        change Magnetic.berezin U m (plusSite a x)=Magnetic.berezin U m 1*((1/2:ℂ)*(plusScale a)^2)*localPlusTrace (Magnetic.massive U m)⁻¹ x
        calc
          _=(((1/2:ℂ)*(plusScale a)^2)*localPlusTrace (Magnetic.massive U m)⁻¹ x)*Magnetic.berezin U m 1:=(div_eq_iff hn).mp hh
          _=_:=by ring)
  simpa [oldPlusContact,map_sub,map_smul,hv] using he

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_singular_contact_projection
#print axioms B7ActualOldOriginalObsGauge.actual_P_singular_contact_projection
