import XuGap.ActualU2FlatInvertibility
import MagneticVacuum.Gauge
import MagneticVacuum.Kinetic
import MagneticVacuum.Normal

/-! The skew part of the flat overlap is invertible. The factorization follows ActualU2FlatInvertibility. -/

noncomputable section
set_option maxHeartbeats 3000000
open Filter Topology MeasureTheory LatticeGap
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU2GaugeMass LatticeDag.Periodic
open scoped Matrix Matrix.Norms.L2Operator
namespace MagneticVacuum

open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2FlatInvertibility XuGap.ActualU2AdmittedSkew XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2GWAlgebra XuGap.ActualU1MatrixSpectralU01

theorem flat_overlap_unit (g : Geometry) : IsUnit (Magnetic.overlap (identityConfig g.n)) := by
  let U := identityConfig g.n
  let X := (flat g.n).H0
  let H := Magnetic.wilsonH U
  let Z := slack H
  let B := binMatrix Z
  have hg : Magnetic.gaugeDensity 0 U ≠ 0 := (gauge_pos 0).ne'
  have hz : ‖Z‖<1 := (slack_bound hg).trans_lt (by norm_num)
  have hH : H^2 = star X * X := by
    rw [pow_two]
    exact (flat g.n).H_square
  have hZ : star Z = Z := by
    unfold Z slack
    have hHs : star H = H := (flat g.n).H_star
    rw [star_sub, star_one, star_smul, star_pow, hHs, show star (1/256 : ℂ) = 1/256 by norm_num]
  have hBs : star B = B := binMatrix_selfadjoint Z hz hZ
  have hBu : IsUnit B := binMatrix_unit Z hz
  have hnorm : Commute X (star X) := flat_X_normal
  have hXs : Commute (star X) B := binMatrix_commute_of Z (star X) hz (by
    dsimp [Z, slack]
    rw [hH]
    exact (Commute.one_right _).sub_right (((Commute.refl _).mul_right hnorm.symm).smul_right _))
  have hD : Magnetic.overlap U = (1/2 : ℂ) • (1 + (1/16 : ℂ) • (X * B)) := by
    unfold Magnetic.overlap polarity
    change (1/2 : ℂ) • (1 + chir * ((1/16 : ℂ) • H * B)) = _
    rw [← mul_assoc, mul_smul_comm, show chir * H = X by change chir * (chir * X) = X; rw [← mul_assoc, actual_chir_sq, one_mul], smul_mul_assoc]
  have ha : X - star X = (2 : ℂ) • kinetic g.n := by
    unfold X
    rw [flat_X_parts, star_add, WilsonEven_star, kinetic_star]
    module
  have hdiff : Magnetic.overlap U - star (Magnetic.overlap U) = ((1/16 : ℂ) • (1 : Op g.n)) * kinetic g.n * B := by
    rw [hD, star_smul, star_add, star_one, star_smul, star_mul, hBs, show star (1/2 : ℂ) = 1/2 by norm_num,
      show star (1/16 : ℂ) = 1/16 by norm_num, ← hXs.eq, ← smul_sub, add_sub_add_left_eq_sub, ← smul_sub, ← sub_mul, ha]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
    module
  have hu : IsUnit (Magnetic.overlap U - star (Magnetic.overlap U)) := by
    rw [hdiff]
    exact ((matrix_scalar_unit (1/16) (by norm_num)).mul (kinetic_unit g)).mul hBu
  exact normal_unit_of_difference _ (normal_overlap hg) hu

end MagneticVacuum

#print axioms MagneticVacuum.flat_overlap_unit
