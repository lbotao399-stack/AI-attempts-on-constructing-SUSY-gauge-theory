import Su2Schur.Spin
import Su2Network.Radius
import Su2Weighted.Majorana
import Su2Schur.Completing

/-! The charge-transpose identity of XuGap.ActualU2AdmittedSkew extends through the convergent series on the common complex chart. -/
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


open ActualU2SpinReality ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2PfaffianBinomial

variable [NeZero n]

theorem spin_polarity {H : Op n} (hh : Hᵀ * J = J * H) (hz : ‖slack H‖ < 1) :
    (polarity H)ᵀ * J = J * polarity H := by
  have hs : (slack H)ᵀ * J = J * slack H := by
    have hp : SemiconjBy J H Hᵀ := hh.symm
    rw [slack,Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_smul,Matrix.transpose_pow,
      sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,(hp.pow_right 2).eq]
  let B := binMatrix (slack H)
  have hb : Bᵀ * J = J * B := binMatrix_bilinear J _ hz hs
  have hc : Commute H B := binMatrix_commute_of _ _ hz (by
    change H * (1 - (1/256:ℂ) • H^2) = (1 - (1/256:ℂ) • H^2) * H
    rw [mul_sub,sub_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc,
      ((Commute.refl H).pow_right 2).eq])
  change (((1/16:ℂ) • H)*B)ᵀ * J = J * (((1/16:ℂ) • H)*B)
  rw [Matrix.transpose_mul,Matrix.transpose_smul,mul_smul_comm,smul_mul_assoc,mul_assoc Bᵀ Hᵀ J,hh,
    ← mul_assoc Bᵀ J H,hb,mul_assoc J B H,hc.eq.symm,smul_mul_assoc,mul_smul_comm]

theorem spin_dirac (m : ℝ) (Z : Links n) (hz : ‖slack (wilson Z)‖ < 1) :
    (dirac m (wilson Z))ᵀ * charge = charge * dirac m (wilson Z) := by
  let S := polarity (wilson Z)
  have hs : Sᵀ * J = J * S := spin_polarity (spin_wilson Z) hz
  have he : (chir * S)ᵀ * charge = charge * (chir * S) := by
    rw [Matrix.transpose_mul,chir_transpose,charge_eq]
    calc
      _ = -(Sᵀ * (chir * J * chir)) := by simp [mul_assoc]
      _ = -(Sᵀ * J) := by rw [chir_J_commute,mul_assoc,actual_chir_sq,mul_one]
      _ = -(J*S) := by rw [hs]
      _ = _ := by simp only [neg_mul,mul_assoc]; rw [← mul_assoc chir chir,actual_chir_sq,one_mul]
  dsimp only [S] at he
  simp only [dirac,Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_one,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,he]

theorem complex_skew_raw (m : ℝ) (Z : Links (n*3)) (hz : ‖slack (wilson Z)‖ < 1) :
    (charge * full m Z)ᵀ = -(charge * full m Z) := by
  have hc : avg Z * charge = charge * avg Z := spin_average Z _
  have he : ((avg Z)ᵀ * avg Z) * charge = charge * ((avg Z)ᵀ * avg Z) := by
    rw [Matrix.mul_assoc,hc,← Matrix.mul_assoc,reverse_charge hc,Matrix.mul_assoc]
  rw [Matrix.transpose_mul,contact_transpose,mul_neg,full,Matrix.transpose_add,Matrix.transpose_mul,
    Matrix.transpose_transpose,add_mul,mul_add,spin_dirac m Z hz,he]

theorem complex_skew {β m M : ℝ} {d : Window} {U : Config (n*3)}
    (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M)
    {u : Chart (n*3)} (hu : Inside d.radius u) :
    let A := charge * full m (move U u)
    IsUnit A ∧ Aᵀ = -A ∧ (A⁻¹)ᵀ = -A⁻¹ := by
  have hz := in_ball U hd (hm.trans hM) hu
  have ha := complex_skew_raw m _ ((plain_ball h (hz.trans (width_small (hm.trans hM)))).2.trans_lt
    (by norm_num))
  exact ⟨Weighted.charge_unit.mul (chart_unit h hm hM hz),ha,inverse_skew ha⟩

end XuGap.Su2Construction.Schur
end
