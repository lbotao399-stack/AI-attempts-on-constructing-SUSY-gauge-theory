import B7ActualOldOriginalAPSurfaceDetBound432

/-! The literal original vacuum Pfaffian squared norm is the original charge
reference squared norm times the massive overlap determinant norm. Derive
directly from the checked binomial congruence, not a foreign Pf convention. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2AdmittedSkew XuGap.ActualU2SpinReality Recon.Flux LatticeGap
open scoped Matrix Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

theorem actual_ordered_det (A:Op n):(orderedMatrix A).det=A.det:=by
  change (Matrix.reindex (slotOrder n) (slotOrder n) A).det=_
  exact Matrix.det_reindex_self _ _

def chargePf (n:ℕ):ℂ:=pfaffianOrdered (slotCount n) (orderedMatrix (charge (n:=n)))

theorem actual_pf_norm_sq_charge_det (D Z:Op n)(hD:D=1-Z)(hz:‖Z‖<1)
    (hzb:Zᵀ*charge=charge*Z):
    ‖pfaffianOrdered (slotCount n) (orderedMatrix ((charge:Op n)*D))‖^2=
      ‖chargePf n‖^2*‖D.det‖:=by
  let B:Op n:=binMatrix Z
  let C:Op n:=charge
  have hcong:Bᵀ*(C*D)*B=C:=by rw [hD];exact binMatrix_congr_to_C C Z hz hzb
  have hpf:=pf_congr_even (slotCount_even n) (orderedMatrix (C*D)) (orderedMatrix B)
  rw [←ordered_transpose,←ordered_mul,←ordered_mul,hcong,actual_ordered_det] at hpf
  have hdet:=congrArg Matrix.det hcong
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at hdet
  have hCunit:IsUnit C:=actual_charge_isUnit
  have hc:C.det≠0:=((Matrix.isUnit_iff_isUnit_det _).mp hCunit).ne_zero
  have he:B.det^2*D.det=1:=by
    apply mul_right_cancel₀ hc
    calc
      _=B.det*(C.det*D.det)*B.det:=by ring
      _=C.det:=hdet
      _=1*C.det:=by simp
  have hpn:=congrArg norm hpf
  rw [norm_mul] at hpn
  have hden:=congrArg norm he
  rw [norm_mul,norm_pow,norm_one] at hden
  change ‖chargePf n‖=‖B.det‖*‖pfaffianOrdered (slotCount n) (orderedMatrix (C*D))‖ at hpn
  rw [hpn,mul_pow,mul_assoc,mul_comm (‖pfaffianOrdered (slotCount n) (orderedMatrix (C*D))‖^2) ‖D.det‖,←mul_assoc,hden,one_mul]

theorem actual_A_vacuum_norm_sq_det (U:Config n)(β m:ℝ)(h:gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1):
    ‖vacuum U m‖^2=‖chargePf n‖^2*‖(massive U m).det‖:=by
  let Z:Op n:=((1-m:ℝ):ℂ) • (1-overlap U)
  have hz:‖Z‖<1:=by
    unfold Z
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hm1)]
    exact (mul_le_mul_of_nonneg_left (overlap_complement_norm β U h) (sub_nonneg.mpr hm1)).trans_lt (by linarith)
  have he:massive U m=1-Z:=by unfold massive Z;module
  have hzb:Zᵀ*charge=charge*Z:=by
    have hh:=actual_massive_charge_bilinear β U h m
    rw [he,Matrix.transpose_sub,Matrix.transpose_one,sub_mul,mul_sub,one_mul,mul_one] at hh
    exact sub_right_inj.mp hh
  exact actual_pf_norm_sq_charge_det _ Z he hz hzb

theorem actual_P_vacuum_norm_sq_det (U:Config n)(β m:ℝ)(h:Magnetic.gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1):
    ‖Magnetic.berezin U m 1‖^2=‖chargePf n‖^2*‖(Magnetic.massive U m).det‖:=by
  let Z:Op n:=((1-m:ℝ):ℂ) • (1-Magnetic.overlap U)
  have hz:‖Z‖<1:=by
    unfold Z
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hm1)]
    exact (mul_le_mul_of_nonneg_left (complement_norm fluxUnitary h) (sub_nonneg.mpr hm1)).trans_lt (by linarith)
  have he:Magnetic.massive U m=1-Z:=by unfold Magnetic.massive Z;module
  have hzb:Zᵀ*charge=charge*Z:=by
    have hh:=MagneticVacuum.skew_at h m
    rw [Magnetic.majorana,he,Matrix.transpose_mul,charge_transpose,Matrix.transpose_sub,Matrix.transpose_one,
      mul_neg,neg_inj,sub_mul,mul_sub,one_mul,mul_one] at hh
    exact sub_right_inj.mp hh
  rw [actual_P_empty_eq_vac]
  exact actual_pf_norm_sq_charge_det _ Z he hz hzb
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_vacuum_norm_sq_det
#print axioms B7ActualOldOriginalObsGauge.actual_P_vacuum_norm_sq_det
