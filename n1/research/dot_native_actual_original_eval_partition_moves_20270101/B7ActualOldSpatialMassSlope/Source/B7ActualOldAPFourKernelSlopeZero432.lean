import B7ActualOldMassVacEndpointSlope432

/-! The first original mass vacuum coefficient itself vanishes at
actual admitted massless nullity at least four. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2VacuumSign
open LatticeGap Recon.Flux Filter Set
open scoped Matrix Topology Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

theorem mass_slope_zero_of_quadratic (D:Op n)(C:ℝ)
    (hz:oldMassVacComplex D 0=0)
    (h:∀m:ℝ,0<m→m≤1→‖oldMassVacComplex D (m:ℂ)‖≤C*m^2):
    oldMassVacSlope D=0:=by
  have hcl:(0:ℝ)∈closure (Set.Ioc (0:ℝ) 1):=by
    rw [closure_Ioc (by norm_num : (0:ℝ)≠1)];norm_num
  letI:NeBot (𝓝[Set.Ioc (0:ℝ) 1] 0):=mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hc:Continuous (fun m:ℝ=>C*m):=continuous_const.mul continuous_id
  have ht:Tendsto (fun m:ℝ=>C*m) (𝓝[Set.Ioc (0:ℝ) 1] 0) (𝓝 0):=by
    simpa using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioc (0:ℝ) 1) (a:=0))
  have hb:‖oldMassVacSlope D‖≤0:=by
    apply le_of_tendsto_of_tendsto (singular_norm_mass_slope D hz) ht
    filter_upwards [eventually_mem_nhdsWithin] with m hm
    apply (div_le_iff₀ hm.1).mpr
    simpa [pow_two,mul_assoc] using h m hm.1 hm.2
  exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))

theorem actual_A_four_kernel_massSlope_zero (g:Geometry)(β:ℝ)(U:Config g.n)
    (h:gaugeDensity β U≠0)(hk:4≤Module.finrank ℂ (LinearMap.ker (overlap U).mulVecLin)):
    oldMassVacSlope (overlap U)=0:=by
  apply mass_slope_zero_of_quadratic _ ‖chargePf g.n‖
  · simpa only [Complex.ofReal_zero] using (oldMassVac_actual_A U 0).trans (actual_A_massless_kernel_vac_zero U β h hk)
  · intro m hm hm1
    rw [oldMassVac_actual_A]
    apply vac_norm_le_mass_sq _ _ m hm.le
    rw [actual_A_vacuum_norm_sq_det U β m h hm hm1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact actual_massless_kernel_det_bound (overlap U) (massive U m) m 4 hm.le hm1 rfl
      (actual_massive_convex_norm _ (actual_A_overlap_norm_le_one β U h) m hm.le hm1) hk

theorem actual_P_four_kernel_massSlope_zero (g:Geometry)(β:ℝ)(U:Config g.n)
    (h:Magnetic.gaugeDensity β U≠0)(hk:4≤Module.finrank ℂ (LinearMap.ker (Magnetic.overlap U).mulVecLin)):
    oldMassVacSlope (Magnetic.overlap U)=0:=by
  apply mass_slope_zero_of_quadratic _ ‖chargePf g.n‖
  · simpa only [Complex.ofReal_zero] using (oldMassVac_actual_P U 0).trans (actual_P_massless_kernel_vac_zero U β h hk)
  · intro m hm hm1
    rw [oldMassVac_actual_P]
    apply vac_norm_le_mass_sq _ _ m hm.le
    rw [actual_P_vacuum_norm_sq_det U β m h hm hm1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact actual_massless_kernel_det_bound (Magnetic.overlap U) (Magnetic.massive U m) m 4 hm.le hm1 rfl
      (actual_massive_convex_norm _ (actual_P_overlap_norm_le_one β U h) m hm.le hm1) hk

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_four_kernel_massSlope_zero
#print axioms B7ActualOldOriginalObsGauge.actual_P_four_kernel_massSlope_zero
