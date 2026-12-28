import XuGap.ActualU2SpinReality
import XuGap.ActualU2PfaffianBinomial
import Mathlib.Data.Matrix.Kronecker
set_option linter.unusedSectionVars false
namespace XuGap.ActualU2AdmittedSkew
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators Kronecker
open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU2GWAlgebra ActualU2SpinReality
open ActualU1AdmittedPolarityU01 ActualU2PfaffianBinomial
variable {n:ℕ} [NeZero n]

theorem binMatrix_commute_of (Z A:Op n) (h:‖Z‖<1) (ha:Commute A Z) : Commute A (binMatrix Z) := by
  have hs := (binMatrix_abs_summable Z h).of_norm.hasSum
  let s : Set (Op n) := {B | Commute A B}
  have hc : IsClosed s := isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  apply hc.mem_of_tendsto hs
  apply Filter.Eventually.of_forall
  intro t
  change A*(∑ k ∈ t, (signCoeff k:ℂ) • Z^k)=(∑ k ∈ t, (signCoeff k:ℂ) • Z^k)*A
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_smul_comm,smul_mul_assoc,(ha.pow_right k).eq]

theorem actual_slack_J_bilinear (U:Config n) : (slack (wilsonH U))ᵀ*J=J*slack (wilsonH U) := by
  let H := wilsonH U
  have hH : Hᵀ*J=J*H := wilson_H_J_bilinear U
  have h2 : (H^2)ᵀ*J=J*H^2 := by
    rw [Matrix.transpose_pow]
    have hsk : SemiconjBy J H Hᵀ := hH.symm
    exact (hsk.pow_right 2).symm
  change (slack H)ᵀ*J=J*slack H
  unfold slack
  rw [Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_smul,sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,h2]

theorem actual_polarity_J_bilinear (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    (polarity (wilsonH U))ᵀ*J=J*polarity (wilsonH U) := by
  let H := wilsonH U
  let Z := slack H
  let B := binMatrix Z
  have hz : ‖Z‖<1 := (actual_slack_admitted β U h).trans_lt (by norm_num)
  have hb : Bᵀ*J=J*B := binMatrix_bilinear J Z hz (actual_slack_J_bilinear U)
  have hH : Hᵀ*J=J*H := wilson_H_J_bilinear U
  have hcomm : Commute H B := binMatrix_commute_of Z H hz (by
    change H*(1-(1/256:ℂ) • H^2)=(1-(1/256:ℂ) • H^2)*H
    simp only [mul_sub,sub_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc]
    rw [((Commute.refl H).pow_right 2).eq])
  change (((1/16:ℂ) • H)*B)ᵀ*J=J*(((1/16:ℂ) • H)*B)
  rw [Matrix.transpose_mul,Matrix.transpose_smul,mul_smul_comm,smul_mul_assoc,mul_assoc Bᵀ Hᵀ J,hH,
    ←mul_assoc Bᵀ J H,hb,mul_assoc J B H,hcomm.eq.symm]
  rw [smul_mul_assoc,mul_smul_comm]

theorem actual_overlap_charge_bilinear (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    (overlap U)ᵀ*charge=charge*overlap U := by
  let S := polarity (wilsonH U)
  have hs : Sᵀ*J=J*S := actual_polarity_J_bilinear β U h
  change ((1/2:ℂ) • (1+chir*S))ᵀ*charge=charge*((1/2:ℂ) • (1+chir*S))
  rw [Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_mul,chir_transpose,
    smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one]
  congr 2
  rw [charge_eq]
  calc
    _ = -(Sᵀ*(chir*J*chir)) := by simp [mul_assoc]
    _ = -(Sᵀ*J) := by rw [chir_J_commute,mul_assoc,actual_chir_sq,mul_one]
    _ = -(J*S) := by rw [hs]
    _ = _ := by simp only [neg_mul,mul_assoc]; rw [←mul_assoc chir chir,actual_chir_sq,one_mul]

theorem actual_massive_charge_bilinear (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (m:ℝ) :
    (massive U m)ᵀ*charge=charge*massive U m := by
  unfold massive
  rw [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,Matrix.transpose_one,
    add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,one_mul,mul_one,
    actual_overlap_charge_bilinear β U h]

theorem actual_majorana_skew (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (m:ℝ) :
    (majoranaMatrix U m)ᵀ= -majoranaMatrix U m := by
  unfold majoranaMatrix
  rw [Matrix.transpose_mul,charge_transpose,mul_neg,actual_massive_charge_bilinear β U h]

#print axioms binMatrix_commute_of
#print axioms actual_slack_J_bilinear
#print axioms actual_polarity_J_bilinear
#print axioms actual_overlap_charge_bilinear
#print axioms actual_massive_charge_bilinear
#print axioms actual_majorana_skew
end
end XuGap.ActualU2AdmittedSkew
