import B7ActualOldMassVacSlope432

/-! A first mass derivative controls the actual massless insertion without
division at singular massless configurations. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2VacuumSign LatticeDag.Exchange
open LatticeGap Recon.Flux Filter Set
open scoped Matrix Topology BigOperators
variable {n:ℕ}[NeZero n]

theorem singular_norm_mass_slope (D:Op n)(hz:oldMassVacComplex D 0=0):
    Tendsto (fun m:ℝ=>‖oldMassVacComplex D (m:ℂ)‖/m)
      (𝓝[Set.Ioc (0:ℝ) 1] 0) (𝓝 ‖oldMassVacSlope D‖):=by
  have ht:Tendsto (fun m:ℝ=>(m:ℂ)) (𝓝[Set.Ioc (0:ℝ) 1] 0) (𝓝[≠] (0:ℂ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Set.Ioc (0:ℝ) 1) (a:=0))
    · filter_upwards [eventually_mem_nhdsWithin] with m hm
      have hh:0<m:=hm.1
      simpa using hh.ne'
  have hs:=((oldMassVac_hasDeriv D).tendsto_slope.comp ht).norm
  apply hs.congr'
  filter_upwards [eventually_mem_nhdsWithin] with m hm
  have hh:0<m:=hm.1
  simp [Function.comp_def,slope_def_field,hz,norm_div,abs_of_pos hh]

theorem endpoint_norm_le_mass_slope (f:ℝ→ℂ)(D:Op n)(C:ℝ)
    (hz:oldMassVacComplex D 0=0)(hf:Continuous f)
    (h:∀m:ℝ,0<m→m≤1→‖f m‖≤C*(‖oldMassVacComplex D (m:ℂ)‖/m)):
    ‖f 0‖≤C*‖oldMassVacSlope D‖:=by
  have hcl:(0:ℝ)∈closure (Set.Ioc (0:ℝ) 1):=by
    rw [closure_Ioc (by norm_num : (0:ℝ)≠1)]
    norm_num
  letI:NeBot (𝓝[Set.Ioc (0:ℝ) 1] 0):=mem_closure_iff_nhdsWithin_neBot.mp hcl
  apply le_of_tendsto_of_tendsto
    (hf.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.mul (singular_norm_mass_slope D hz))
  filter_upwards [eventually_mem_nhdsWithin] with m hm
  exact h m hm.1 hm.2

theorem actual_A_massless_singular_vac_zero (U:Config n)(β:ℝ)
    (h:gaugeDensity β U≠0)(hs:¬IsUnit (overlap U)):vacuum U 0=0:=by
  have hd:(overlap U).det=0:=by
    by_contra hh
    exact hs ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hh))
  have hv:=actual_A_massless_vacuum_norm_sq_det U β h
  rw [show massive U 0=overlap U by simp [massive],hd,norm_zero,mul_zero] at hv
  apply norm_eq_zero.mp
  by_contra hn
  exact (pow_ne_zero 2 hn) hv

theorem actual_P_massless_singular_vac_zero (U:Config n)(β:ℝ)
    (h:Magnetic.gaugeDensity β U≠0)(hs:¬IsUnit (Magnetic.overlap U)):
    Magnetic.berezin U 0 1=0:=by
  have hd:(Magnetic.overlap U).det=0:=by
    by_contra hh
    exact hs ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hh))
  have hv:=actual_P_massless_vacuum_norm_sq_det U β h
  rw [show Magnetic.massive U 0=Magnetic.overlap U by simp [Magnetic.massive],hd,norm_zero,mul_zero] at hv
  apply norm_eq_zero.mp
  by_contra hn
  exact (pow_ne_zero 2 hn) hv

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.endpoint_norm_le_mass_slope
#print axioms B7ActualOldOriginalObsGauge.actual_A_massless_singular_vac_zero
#print axioms B7ActualOldOriginalObsGauge.actual_P_massless_singular_vac_zero
