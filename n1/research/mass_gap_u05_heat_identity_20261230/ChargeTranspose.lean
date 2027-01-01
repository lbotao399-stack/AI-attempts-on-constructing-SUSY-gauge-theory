import ThermalWords.TransposeFlow
import ThermalWords.MassEquation
import ThermalWords.Orientation

/-! The ordered massive kernel is skew for every heat parameter and every real mass. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1PolaritySpectralU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {H : Op n} (h : H.IsHermitian)
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
open XuGap.OriginalMeasure

theorem filling_bilinear (e : Hᵀ * J = J * H) (u : ℝ) :
    (filling h u)ᵀ * J = J * filling h u := by
  have t : J * (transfer H u + 1) = (transfer H u + 1)ᵀ * J := by
    rw [Matrix.transpose_add,Matrix.transpose_one,add_mul,mul_add,
      one_mul,mul_one,transfer_bilinear e]
  have a : (filling h u)ᵀ * J * (transfer H u + 1) = J * filling h u * (transfer H u + 1) := by
    rw [mul_assoc,t,← mul_assoc,← Matrix.transpose_mul,solves_other,transfer_bilinear e,
      mul_assoc,(show _ * _ = _ from filling_solves h u)]
  have g := congrArg (· * (1 - filling h u)) a
  simpa only [mul_assoc,solves_invertible h u,mul_one] using g

theorem soft_bilinear (e : Hᵀ * J = J * H) (u : ℝ) :
    (soft (filling h u))ᵀ * charge = charge * soft (filling h u) := by
  let S := (2:ℂ) • filling h u - 1
  have t : Sᵀ * J = J * S := by
    unfold S
    rw [Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_smul,sub_mul,mul_sub,
      smul_mul_assoc,mul_smul_comm,filling_bilinear h e,one_mul,mul_one]
  change ((1/2:ℂ) • (1+chir*S))ᵀ * charge = charge * ((1/2:ℂ) • (1+chir*S))
  rw [Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_mul,
    chir_transpose,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one]
  congr 2
  rw [charge_eq]
  calc
    _ = -(Sᵀ*(chir*J*chir)) := by simp [mul_assoc]
    _ = -(Sᵀ*J) := by rw [chir_J_commute,mul_assoc,actual_chir_sq,mul_one]
    _ = -(J*S) := by rw [t]
    _ = _ := by simp only [neg_mul,mul_assoc]; rw [←mul_assoc chir chir,actual_chir_sq,one_mul]

theorem soft_skew (e : Hᵀ * J = J * H) (u m : ℝ) :
    Skew (orderedMatrix (charge * withMass (soft (filling h u)) m)) := by
  let D := withMass (soft (filling h u)) m
  have t : Dᵀ * charge = charge * D := by
    unfold D withMass
    rw [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,Matrix.transpose_one,
      add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
      one_mul,mul_one,soft_bilinear h e]
  have a : (charge * D)ᵀ = -(charge * D) := by
    rw [Matrix.transpose_mul,charge_transpose,mul_neg,t]
  intro i j
  exact Matrix.ext_iff.mpr a _ _

#print axioms ThermalWords.filling_bilinear
#print axioms ThermalWords.soft_bilinear
#print axioms ThermalWords.soft_skew

end ThermalWords
end
