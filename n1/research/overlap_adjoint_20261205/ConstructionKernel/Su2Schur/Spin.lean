import Su2Network.Sparse
import Su2Weighted.AverageChart
import Su2Block.Spin
import Su2Construction.WickData
import XuGap.ActualU2AdmittedSkew

/-! Extension of the real identities in XuGap.ActualU2SpinReality to independent complex link entries, with algebraic transpose on reverse links. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Network
open CliffordAlgebra
variable {n l : ℕ}


open ActualU2SpinReality ActualU2GWAlgebra

variable [NeZero n]

theorem spin_hop (Z : Links n) (μ : Fin 4) (P : Matrix (Fin 4) (Fin 4) ℂ) :
    hopLink Z μ * liftSpin P = liftSpin P * hopLink Z μ := by
  ext i j
  rw [spin_right,spin_left]
  by_cases hx : j.1 = advance i.1 μ
  · simp [hop_at,hx,ite_mul,mul_ite,mul_comm]
  simp [hop_at,hx]

omit [NeZero n] in
theorem spin_average (Z : Links (n*3)) (P : Matrix (Fin 4) (Fin 4) ℂ) :
    avg Z * liftSpin P = liftSpin P * avg Z := by
  ext i j
  rw [spin_right,spin_left]
  by_cases hx : i.1 = ((cells n).symm j.1).1
  · simp [avg_at,hx,ite_mul,mul_ite,mul_comm]
  simp [avg_at,hx]

omit [NeZero n] in
theorem reverse_charge {B : Matrix (Slot n) (Slot l) ℂ} (h : B * charge = charge * B) :
    Bᵀ * charge = charge * Bᵀ := by
  have ht := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul,Matrix.transpose_mul,contact_transpose,contact_transpose,
    Matrix.neg_mul,Matrix.mul_neg,neg_inj] at ht
  exact ht.symm

theorem gamma_charge (μ : Fin 4) :
    (liftSpin (n:=n) (gammaSpin μ))ᵀ * charge = -(charge * liftSpin (gammaSpin μ)) := by
  rw [charge_eq,← mul_assoc,mul_neg,lift_gamma_J]
  simp only [neg_mul,neg_neg,mul_assoc,chir_gamma_anti,mul_neg]

theorem direction_charge (Z : Links n) (μ : Fin 4) :
    ((1 - (1/2:ℂ) • (hopLink Z μ + (hopLink Z μ)ᵀ)) +
      liftSpin (gammaSpin μ) * ((1/2:ℂ) • (hopLink Z μ - (hopLink Z μ)ᵀ)))ᵀ * charge =
    charge * ((1 - (1/2:ℂ) • (hopLink Z μ + (hopLink Z μ)ᵀ)) +
      liftSpin (gammaSpin μ) * ((1/2:ℂ) • (hopLink Z μ - (hopLink Z μ)ᵀ))) := by
  let X := hopLink Z μ
  let Y := liftSpin (n:=n) (gammaSpin μ)
  have hc : X * charge = charge * X := spin_hop Z μ _
  have hg : X * Y = Y * X := spin_hop Z μ _
  have ht : Xᵀ * Y = Y * Xᵀ := by
    have h := congrArg Matrix.transpose (spin_hop Z μ (gammaSpin μ)ᵀ)
    rw [Matrix.transpose_mul,Matrix.transpose_mul,liftSpin_transpose,Matrix.transpose_transpose] at h
    exact h.symm
  have hr := reverse_charge hc
  change ((1 - (1/2:ℂ) • (X+Xᵀ)) + Y * ((1/2:ℂ) • (X-Xᵀ)))ᵀ * charge =
    charge * ((1 - (1/2:ℂ) • (X+Xᵀ)) + Y * ((1/2:ℂ) • (X-Xᵀ)))
  rw [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_sub,Matrix.transpose_one,
    Matrix.transpose_smul,Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_add,
    Matrix.transpose_transpose,add_comm Xᵀ,add_mul,mul_add]
  congr 1
  · simp only [sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,hc,hr]
  have hy : Yᵀ * charge = -(charge * Y) := gamma_charge μ
  rw [mul_assoc,hy,mul_neg,← neg_mul,← smul_neg,neg_sub]
  simp only [smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,← mul_assoc,hc,hr]
  rw [mul_assoc,mul_assoc charge Xᵀ,hg,ht,← mul_assoc,← mul_assoc]

theorem spin_wilson (Z : Links n) : (wilson Z)ᵀ * J = J * wilson Z := by
  have hc : chir (n:=n) * J = -charge := by rw [charge_eq,neg_mul,neg_neg,chir_J_commute]
  unfold wilson Weighted.kernel
  rw [Matrix.transpose_mul,chir_transpose,mul_assoc,hc,← mul_assoc J,← chir_J_commute,hc,
    mul_neg,neg_mul,Matrix.transpose_add,Matrix.transpose_neg,Matrix.transpose_one,
    Matrix.transpose_sum,add_mul,mul_add,Finset.sum_mul,Finset.mul_sum,neg_mul,one_mul,mul_neg,mul_one]
  simp_rw [direction_charge]

end XuGap.Su2Construction.Schur
end
