import B7ActualOldMassVacEndpointSlope432

/-! Actual finite old contact-subtracted local plus source controlled by
the first mass coefficient on each own admitted gauge. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2VacuumSign XuGap.ActualU1SourceWellDefinedU01 LatticeDag.Exchange
open LatticeGap Recon.Flux
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem actual_A_plus_mass_continuous (U:Config n)(a:ℝ)(x:Site n):
    Continuous (fun m:ℝ=>berezin U m (plusSite a x)):=by
  simp only [plusSite,map_smul,map_sum,smul_eq_mul,actual_A_berezin_two_basis]
  apply continuous_const.mul
  apply continuous_finsetSum _; intro i _
  apply continuous_finsetSum _; intro j _
  apply continuous_const.mul
  apply continuous_finsetSum _; intro k _
  unfold fieldWord
  apply orderedWord_continuous
  · unfold orderedMatrix majoranaMatrix massive
    fun_prop
  · exact continuous_const

theorem actual_P_plus_mass_continuous (U:Config n)(a:ℝ)(x:Site n):
    Continuous (fun m:ℝ=>Magnetic.berezin U m (plusSite a x)):=by
  simp only [plusSite,map_smul,map_sum,smul_eq_mul,actual_P_berezin_two_basis]
  apply continuous_const.mul
  apply continuous_finsetSum _; intro i _
  apply continuous_finsetSum _; intro j _
  apply continuous_const.mul
  apply continuous_finsetSum _; intro k _
  unfold Magnetic.fieldWord
  apply orderedWord_continuous
  · unfold orderedMatrix Magnetic.majorana Magnetic.massive
    fun_prop
  · exact continuous_const

def plusBudget (a:ℝ):ℝ:=‖(1/2:ℂ)*(plusScale a)^2‖*plusCoeffBudget

theorem plusBudget_nonneg (a:ℝ):0≤plusBudget a:=by
  unfold plusBudget plusCoeffBudget
  positivity

theorem actual_A_contact_massless_slope_bound (g:Geometry)(β a:ℝ)(U:Config g.n)(x:Site g.n)
    (h:gaugeDensity β U≠0):
    ‖berezin U 0 (oldPlusContact a x)‖≤plusBudget a*‖oldMassVacSlope (overlap U)‖:=by
  by_cases hu:IsUnit (overlap U)
  · rw [actual_A_contact_zero_unit g β a U x h hu,norm_zero]
    exact mul_nonneg (plusBudget_nonneg _) (norm_nonneg _)
  have hv:=actual_A_massless_singular_vac_zero U β h hu
  have hz:oldMassVacComplex (overlap U) 0=0:=by simpa only [Complex.ofReal_zero] using (oldMassVac_actual_A U 0).trans hv
  have hb:=endpoint_norm_le_mass_slope (fun m=>berezin U m (plusSite a x))
      (overlap U) (plusBudget a) hz (actual_A_plus_mass_continuous U a x) (by
        intro m hm hm1
        have hp:=XuGap.ActualU2ChargeOrientation.actual_pointwise_massive_positive g β U h m hm hm1
        have hn:0<‖vacuum U m‖:=norm_pos_iff.mpr (by
          intro hz0;rw [hz0,Complex.zero_re] at hp;exact (lt_irrefl _ hp))
        have hh:=actual_A_plus_site_bound g β m a U x h hm hm1
        rw [norm_div] at hh
        change ‖berezin U m (plusSite a x)‖/‖vacuum U m‖≤plusBudget a*(1/m) at hh
        rw [oldMassVac_actual_A]
        calc
          _≤(plusBudget a*(1/m))*‖vacuum U m‖:=(div_le_iff₀ hn).mp hh
          _=_:=by ring)
  simpa [oldPlusContact,map_sub,map_smul,actual_A_berezin_one,hv] using hb

theorem actual_P_contact_massless_slope_bound (g:Geometry)(β a:ℝ)(U:Config g.n)(x:Site g.n)
    (h:Magnetic.gaugeDensity β U≠0):
    ‖Magnetic.berezin U 0 (oldPlusContact a x)‖≤plusBudget a*‖oldMassVacSlope (Magnetic.overlap U)‖:=by
  by_cases hu:IsUnit (Magnetic.overlap U)
  · rw [actual_P_contact_zero_unit g β a U x h hu,norm_zero]
    exact mul_nonneg (plusBudget_nonneg _) (norm_nonneg _)
  have hv:=actual_P_massless_singular_vac_zero U β h hu
  have hz:oldMassVacComplex (Magnetic.overlap U) 0=0:=by simpa only [Complex.ofReal_zero] using (oldMassVac_actual_P U 0).trans hv
  have hb:=endpoint_norm_le_mass_slope (fun m=>Magnetic.berezin U m (plusSite a x))
      (Magnetic.overlap U) (plusBudget a) hz (actual_P_plus_mass_continuous U a x) (by
        intro m hm hm1
        have hp:=actual_P_pointwise_massive_positive g β m U h hm hm1
        have hn:0<‖Magnetic.berezin U m 1‖:=norm_pos_iff.mpr (by
          intro hz0;rw [hz0,Complex.zero_re] at hp;exact (lt_irrefl _ hp))
        have hh:=actual_P_plus_site_bound g β m a U x h hm hm1
        rw [norm_div] at hh
        change ‖Magnetic.berezin U m (plusSite a x)‖/‖Magnetic.berezin U m 1‖≤plusBudget a*(1/m) at hh
        rw [oldMassVac_actual_P]
        calc
          _≤(plusBudget a*(1/m))*‖Magnetic.berezin U m 1‖:=(div_le_iff₀ hn).mp hh
          _=_:=by ring)
  simpa [oldPlusContact,map_sub,map_smul,hv] using hb
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_contact_massless_slope_bound
#print axioms B7ActualOldOriginalObsGauge.actual_P_contact_massless_slope_bound
