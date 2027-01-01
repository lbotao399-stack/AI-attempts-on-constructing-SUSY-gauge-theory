import B7ActualOldOriginalPfVacDet432

/-! The exact actual original squared vacuum/determinant relation extends
to the massless endpoint by polynomial continuity, even when either side
vanishes. No inversion or nonzero Pfaffian premise at m=0. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2VacuumSign
open LatticeGap Recon.Flux
open scoped Matrix Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

theorem actual_A_massive_det_continuous (U:Config n):Continuous (fun m:ℝ=>(massive U m).det):=by
  apply Continuous.matrix_det
  unfold massive
  fun_prop

theorem actual_P_massive_det_continuous (U:Config n):Continuous (fun m:ℝ=>(Magnetic.massive U m).det):=by
  apply Continuous.matrix_det
  unfold Magnetic.massive
  fun_prop

theorem actual_endpoint_eq_of_positive {f g:ℝ→ℝ}(hf:Continuous f)(hg:Continuous g)
    (h:∀m:ℝ,0<m→m≤1→f m=g m):f 0=g 0:=by
  have hs:Set.Ioc (0:ℝ) 1⊆{m|f m=g m}:=fun m hm=>h m hm.1 hm.2
  have hz:(0:ℝ)∈closure (Set.Ioc (0:ℝ) 1):=by rw [closure_Ioc (by norm_num : (0:ℝ)≠1)];norm_num
  exact closure_minimal hs (isClosed_eq hf hg) hz

theorem actual_A_massless_vacuum_norm_sq_det (U:Config n)(β:ℝ)(h:gaugeDensity β U≠0):
    ‖vacuum U 0‖^2=‖chargePf n‖^2*‖(massive U 0).det‖:=by
  apply actual_endpoint_eq_of_positive (f:=fun m=>‖vacuum U m‖^2) (g:=fun m=>‖chargePf n‖^2*‖(massive U m).det‖)
  · exact (vacuum_mass_continuous U).norm.pow _
  · exact (actual_A_massive_det_continuous U).norm.const_mul _
  · intro m hm hm1
    exact actual_A_vacuum_norm_sq_det U β m h hm hm1

theorem actual_P_massless_vacuum_norm_sq_det (U:Config n)(β:ℝ)(h:Magnetic.gaugeDensity β U≠0):
    ‖Magnetic.berezin U 0 1‖^2=‖chargePf n‖^2*‖(Magnetic.massive U 0).det‖:=by
  simp_rw [actual_P_empty_eq_vac]
  apply actual_endpoint_eq_of_positive (f:=fun m=>‖vac U m‖^2) (g:=fun m=>‖chargePf n‖^2*‖(Magnetic.massive U m).det‖)
  · exact (vac_continuous U).norm.pow _
  · exact (actual_P_massive_det_continuous U).norm.const_mul _
  · intro m hm hm1
    have hh:=actual_P_vacuum_norm_sq_det U β m h hm hm1
    rw [actual_P_empty_eq_vac] at hh
    exact hh
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_massless_vacuum_norm_sq_det
#print axioms B7ActualOldOriginalObsGauge.actual_P_massless_vacuum_norm_sq_det
