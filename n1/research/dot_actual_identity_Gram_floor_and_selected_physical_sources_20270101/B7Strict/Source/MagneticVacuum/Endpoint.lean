import B7ActualOldOriginalAPPositivePhysicalLaw432
import XuGap.ActualU2EndpointBridge

/-! Transport the ordered magnetic Pfaffian to a small positive mass. Argument adapted from ActualU2EndpointBridge. -/

noncomputable section
set_option maxHeartbeats 3000000
open Filter Topology MeasureTheory LatticeGap
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU2GaugeMass LatticeDag.Periodic
open scoped Matrix Matrix.Norms.L2Operator
namespace MagneticVacuum

open Recon.Flux XuGap.ActualU2SpinReality XuGap.ActualU2AdmittedSkew
open XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial XuGap.ActualU2EndpointBridge
open XuGap.ActualU1SourceWellDefinedU01

theorem skew_at {n : ℕ} [NeZero n] {U : Config n} {β : ℝ}
    (hg : Magnetic.gaugeDensity β U ≠ 0) (m : ℝ) :
    (Magnetic.majorana U m)ᵀ = -Magnetic.majorana U m := by
  unfold Magnetic.majorana Magnetic.massive
  rw [Matrix.transpose_mul, charge_transpose, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_one, mul_neg, add_mul, mul_add,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, one_mul, mul_one,
    fluxBilinear n β U hg]

theorem vacuum_ne_of_unit (g : Geometry) (β : ℝ) (U : Config g.n)
    (h : Magnetic.gaugeDensity β U ≠ 0) (hu : IsUnit (Magnetic.overlap U)) : vac U 0 ≠ 0 := by
  let D := Magnetic.overlap U
  obtain ⟨u,hu⟩ := hu
  let R : Op g.n := ↑(u⁻¹)
  have hDR : D*R=1 := by change Magnetic.overlap U*(↑(u⁻¹):Op g.n)=1; rw [←hu,←Units.val_mul,mul_inv_cancel]; rfl
  let K : Op g.n := R*(1-D)
  let m : ℝ := 1/(2*(1+‖K‖))
  have hm : 0 < m := by dsimp [m]; positivity
  have hm1 : m≤1 := by dsimp [m]; apply (div_le_one (by positivity)).2; linarith [norm_nonneg K]
  let Z : Op g.n := (-m:ℝ) • K
  have hz : ‖Z‖<1 := by
    dsimp [Z]
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hm.le]
    dsimp [m]
    rw [one_div,inv_mul_eq_div]
    apply (div_lt_one (by positivity)).2
    linarith [norm_nonneg K]
  have he : Magnetic.massive U m=D*(1-Z) := by
    change (m:ℂ) • (1:Op g.n)+((1-m:ℝ):ℂ) • D=D*(1-(-m:ℝ) • (R*(1-D)))
    rw [mul_sub,mul_one,mul_smul_comm,←mul_assoc D R,hDR,one_mul]
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
    push_cast
    ring
  let C : Op g.n := Magnetic.majorana U 0
  have hc : C=charge*D := by simp [C,Magnetic.majorana,Magnetic.massive,D]
  have hcsk : Cᵀ= -C := skew_at h 0
  have hmC : Magnetic.majorana U m=C*(1-Z) := by unfold Magnetic.majorana; rw [he,hc,mul_assoc]
  have hmCsk : (C*(1-Z))ᵀ= -(C*(1-Z)) := by rw [←hmC,skew_at h m]
  have hCZ : (C*Z)ᵀ= -(C*Z) := by
    rw [show C*Z=C-C*(1-Z) by rw [mul_sub,mul_one]; abel,Matrix.transpose_sub,hcsk,hmCsk]
    abel
  have hzb : Zᵀ*C=C*Z := by
    rw [Matrix.transpose_mul,hcsk,mul_neg,neg_inj] at hCZ
    exact hCZ
  have H := pf_congr_even (slotCount_even g.n) (orderedMatrix (C*(1-Z))) (orderedMatrix (binMatrix Z))
  rw [←ordered_transpose,←ordered_mul,←ordered_mul,binMatrix_congr_to_C C Z hz hzb,←hmC] at H
  change vac U 0=(orderedMatrix (binMatrix Z)).det*vac U m at H
  have hc1 := XuGap.ActualU2ChargeOrientation.actual_reference_charge_positive g
  have hcn : pfaffianOrdered (slotCount g.n) (orderedMatrix (charge (n := g.n))) ≠ 0 :=
    fun hv => by simp [hv] at hc1
  rw [H]
  exact mul_ne_zero (binMatrix_det_nonzero Z hz) (vac_ne fluxUnitary fluxBilinear h hm hm1 hcn)

end MagneticVacuum

#print axioms MagneticVacuum.skew_at
#print axioms MagneticVacuum.vacuum_ne_of_unit
