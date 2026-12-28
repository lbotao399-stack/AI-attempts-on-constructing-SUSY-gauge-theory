import XuGap.ActualU2ChargeOrientation
import XuGap.ActualU2DenominatorBridge
set_option linter.unusedSectionVars false
namespace XuGap.ActualU2EndpointBridge
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open ActualFiniteSU2OverlapU01 ActualU2AdmittedSkew ActualU2VacuumSign ActualU2PfaffianBinomial ActualU2ChargeOrientation
open ActualU2DenominatorBridge ActualU2GaugeMass

theorem binMatrix_det_nonzero {n:ℕ} [NeZero n] (Z:Op n) (hz:‖Z‖<1) :
    (orderedMatrix (binMatrix Z)).det≠0 := by
  change (Matrix.reindex (slotOrder n) (slotOrder n) (binMatrix Z)).det≠0
  rw [Matrix.det_reindex_self]
  have hh := congrArg Matrix.det (binMatrix_square_mul Z hz)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_one] at hh
  intro h0
  rw [h0,zero_mul,zero_mul] at hh
  exact zero_ne_one hh

/-- At any actual invertible massless overlap field, the literal ordered
vacuum is nonzero.  Compare to a small positive mass at the SAME field by
exact bilinear binomial congruence; no mass-dependent target measure. -/
theorem massless_vacuum_nonzero_of_overlap_unit (g:Geometry) (β:ℝ) (U:Config g.n)
    (h:gaugeDensity β U≠0) (hu:IsUnit (overlap U)) : vacuum U 0≠0 := by
  let D := overlap U
  obtain ⟨u,hu⟩ := hu
  let R : Op g.n := ↑(u⁻¹)
  have hDR : D*R=1 := by change overlap U*(↑(u⁻¹):Op g.n)=1; rw [←hu,←Units.val_mul,mul_inv_cancel]; rfl
  let K : Op g.n := R*(1-D)
  let m : ℝ := 1/(2*(1+‖K‖))
  have hm : 0<m := by dsimp [m]; positivity
  have hm1 : m≤1 := by dsimp [m]; apply (div_le_one (by positivity)).2; linarith [norm_nonneg K]
  let Z : Op g.n := (-m:ℝ) • K
  have hz : ‖Z‖<1 := by
    dsimp [Z]
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hm.le]
    dsimp [m]
    rw [one_div,inv_mul_eq_div]
    apply (div_lt_one (by positivity)).2
    linarith [norm_nonneg K]
  have he : massive U m=D*(1-Z) := by
    change (m:ℂ) • (1:Op g.n)+((1-m:ℝ):ℂ) • D=D*(1-(-m:ℝ) • (R*(1-D)))
    rw [mul_sub,mul_one,mul_smul_comm,←mul_assoc D R,hDR,one_mul]
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
    push_cast
    ring
  let C : Op g.n := majoranaMatrix U 0
  have hc : C=charge*D := by simp [C,majoranaMatrix,massive,D]
  have hcsk : Cᵀ= -C := actual_majorana_skew β U h 0
  have hmC : majoranaMatrix U m=C*(1-Z) := by unfold majoranaMatrix; rw [he,hc,mul_assoc]
  have hmCsk : (C*(1-Z))ᵀ= -(C*(1-Z)) := by rw [←hmC,actual_majorana_skew β U h m]
  have hCZ : (C*Z)ᵀ= -(C*Z) := by
    rw [show C*Z=C-C*(1-Z) by rw [mul_sub,mul_one]; abel,Matrix.transpose_sub,hcsk,hmCsk]
    abel
  have hzb : Zᵀ*C=C*Z := by
    rw [Matrix.transpose_mul,hcsk,mul_neg,neg_inj] at hCZ
    exact hCZ
  have H := pf_congr_even (slotCount_even g.n) (orderedMatrix (C*(1-Z))) (orderedMatrix (binMatrix Z))
  rw [←ordered_transpose,←ordered_mul,←ordered_mul,binMatrix_congr_to_C C Z hz hzb,←hmC] at H
  change vacuum U 0=(orderedMatrix (binMatrix Z)).det*vacuum U m at H
  have hpm := (actual_pointwise_massive_positive g β U h m hm hm1).ne'
  have hpn : vacuum U m≠0 := by intro he0; rw [he0,Complex.zero_re] at hpm; exact hpm rfl
  rw [H]
  exact mul_ne_zero (binMatrix_det_nonzero Z hz) hpn

theorem original_massless_denominator_positive_of_flat_overlap_unit (g:Geometry) (β:ℝ)
    (hflat:IsUnit (overlap (identityConfig g.n))) : 0<(denominator (n:=g.n) β 0).re := by
  apply denominator_positive_of_original_reference β (actual_reference_charge_positive g)
  exact massless_vacuum_nonzero_of_overlap_unit g β (identityConfig g.n) (identity_gauge_positive β).ne' hflat

#print axioms binMatrix_det_nonzero
#print axioms massless_vacuum_nonzero_of_overlap_unit
#print axioms original_massless_denominator_positive_of_flat_overlap_unit
end
end XuGap.ActualU2EndpointBridge
