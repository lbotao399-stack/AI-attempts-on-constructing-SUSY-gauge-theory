import B7ActualOldOriginalMasslessKernelDet432
import B7ActualOldOriginalAPOwnPlusBound432

/-! At an actual massless configuration with at least four zero modes,
the original undivided two-word insertion vanishes. Positive-mass Wick
identity is used only off the endpoint; exact continuity then pays m=0.
No kernel claim for magnetic or anti-periodic configurations is assumed. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1SourceWellDefinedU01 XuGap.ActualU2VacuumSign
open LatticeGap Recon.Flux
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n:ℕ}[NeZero n]

theorem vac_norm_le_mass_sq (v C:ℂ)(m:ℝ)(hm:0≤m)(h:‖v‖^2≤‖C‖^2*m^4):
    ‖v‖≤‖C‖*m^2:=by
  apply (sq_le_sq₀ (norm_nonneg v) (mul_nonneg (norm_nonneg C) (sq_nonneg m))).mp
  rw [mul_pow,←pow_mul]
  exact h

theorem actual_A_four_kernel_twoWord_small (g:Geometry)(β m:ℝ)(U:Config g.n)(i j:Slot g.n)
    (hA:gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1)
    (hk:4≤Module.finrank ℂ (LinearMap.ker (overlap U).mulVecLin)):
    ‖fieldWord U m 2 ![basisField j,basisField i]‖≤‖chargePf g.n‖*m:=by
  have hdet:=actual_massless_kernel_det_bound (overlap U) (massive U m) m 4 hm.le hm1 rfl
    (actual_massive_convex_norm _ (actual_A_overlap_norm_le_one β U hA) m hm.le hm1) hk
  have hvp:‖vacuum U m‖≤‖chargePf g.n‖*m^2:=by
    apply vac_norm_le_mass_sq _ _ m hm.le
    rw [actual_A_vacuum_norm_sq_det U β m hA hm hm1]
    exact mul_le_mul_of_nonneg_left hdet (by positivity)
  have hv:vacuum U m≠0:=by
    have hp:=XuGap.ActualU2ChargeOrientation.actual_pointwise_massive_positive g β U hA m hm hm1
    intro hz;rw [hz,Complex.zero_re] at hp;exact (lt_irrefl _ hp)
  have h:=actual_A_twoWord_bound g β m U i j hA hm hm1
  rw [norm_div] at h
  have hn:0<‖vacuum U m‖:=norm_pos_iff.mpr hv
  calc
    _≤(1/m)*‖vacuum U m‖:=(div_le_iff₀ hn).mp h
    _≤(1/m)*(‖chargePf g.n‖*m^2):=mul_le_mul_of_nonneg_left hvp (by positivity)
    _=_:=by field_simp [hm.ne']

theorem actual_P_four_kernel_twoWord_small (g:Geometry)(β m:ℝ)(U:Config g.n)(i j:Slot g.n)
    (hP:Magnetic.gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1)
    (hk:4≤Module.finrank ℂ (LinearMap.ker (Magnetic.overlap U).mulVecLin)):
    ‖Magnetic.fieldWord U m 2 ![basisField j,basisField i]‖≤‖chargePf g.n‖*m:=by
  have hdet:=actual_massless_kernel_det_bound (Magnetic.overlap U) (Magnetic.massive U m) m 4 hm.le hm1 rfl
    (actual_massive_convex_norm _ (actual_P_overlap_norm_le_one β U hP) m hm.le hm1) hk
  have hvp:‖Magnetic.berezin U m 1‖≤‖chargePf g.n‖*m^2:=by
    apply vac_norm_le_mass_sq _ _ m hm.le
    rw [actual_P_vacuum_norm_sq_det U β m hP hm hm1]
    exact mul_le_mul_of_nonneg_left hdet (by positivity)
  have hv:Magnetic.berezin U m 1≠0:=by
    have hp:=actual_P_pointwise_massive_positive g β m U hP hm hm1
    intro hz;rw [hz,Complex.zero_re] at hp;exact (lt_irrefl _ hp)
  have h:=actual_P_twoWord_bound g β m U i j hP hm hm1
  rw [norm_div] at h
  have hn:0<‖Magnetic.berezin U m 1‖:=norm_pos_iff.mpr hv
  calc
    _≤(1/m)*‖Magnetic.berezin U m 1‖:=(div_le_iff₀ hn).mp h
    _≤(1/m)*(‖chargePf g.n‖*m^2):=mul_le_mul_of_nonneg_left hvp (by positivity)
    _=_:=by field_simp [hm.ne']

theorem actual_endpoint_small_eq_zero (f:ℝ→ℂ)(C:ℝ)(hf:Continuous f)
    (h:∀m:ℝ,0<m→m≤1→‖f m‖≤C*m):f 0=0:=by
  have hs:Set.Ioc (0:ℝ) 1⊆{m|‖f m‖≤C*m}:=fun m hm=>h m hm.1 hm.2
  have hz:(0:ℝ)∈closure (Set.Ioc (0:ℝ) 1):=by rw [closure_Ioc (by norm_num : (0:ℝ)≠1)];norm_num
  have hb:‖f 0‖≤C*0:=closure_minimal hs (isClosed_le hf.norm (continuous_const.mul continuous_id)) hz
  exact norm_eq_zero.mp (le_antisymm (by simpa using hb) (norm_nonneg _))

theorem actual_A_four_kernel_twoWord_zero (g:Geometry)(β:ℝ)(U:Config g.n)(i j:Slot g.n)
    (hA:gaugeDensity β U≠0)(hk:4≤Module.finrank ℂ (LinearMap.ker (overlap U).mulVecLin)):
    fieldWord U 0 2 ![basisField j,basisField i]=0:=by
  apply actual_endpoint_small_eq_zero (fun m:ℝ=>fieldWord U m 2 ![basisField j,basisField i]) ‖chargePf g.n‖
  · unfold fieldWord
    apply orderedWord_continuous
    · unfold orderedMatrix majoranaMatrix massive
      fun_prop
    · exact continuous_const
  · exact fun m hm hm1=>actual_A_four_kernel_twoWord_small g β m U i j hA hm hm1 hk

theorem actual_P_four_kernel_twoWord_zero (g:Geometry)(β:ℝ)(U:Config g.n)(i j:Slot g.n)
    (hP:Magnetic.gaugeDensity β U≠0)(hk:4≤Module.finrank ℂ (LinearMap.ker (Magnetic.overlap U).mulVecLin)):
    Magnetic.fieldWord U 0 2 ![basisField j,basisField i]=0:=by
  apply actual_endpoint_small_eq_zero (fun m:ℝ=>Magnetic.fieldWord U m 2 ![basisField j,basisField i]) ‖chargePf g.n‖
  · unfold Magnetic.fieldWord
    apply orderedWord_continuous
    · unfold orderedMatrix Magnetic.majorana Magnetic.massive
      fun_prop
    · exact continuous_const
  · exact fun m hm hm1=>actual_P_four_kernel_twoWord_small g β m U i j hP hm hm1 hk
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_four_kernel_twoWord_zero
#print axioms B7ActualOldOriginalObsGauge.actual_P_four_kernel_twoWord_zero
