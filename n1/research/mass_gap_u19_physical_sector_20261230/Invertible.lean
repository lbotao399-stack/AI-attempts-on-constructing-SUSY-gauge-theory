import PhysicalSector.Holonomy
import PhysicalSector.Kinetic
import Recon.Proof.FluxNonneg

/-! The actual overlap of P at zero mass and identity links. We use the
binomial calculus of ActualU2FlatInvertibility with the magnetic frame. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU2AdmittedSkew XuGap.ActualU2GWAlgebra XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2PfaffianBinomial XuGap.ActualU1MatrixSpectralU01
open LatticeDag.Periodic
namespace PhysicalSector

theorem magnetic_normal {n : ℕ} [NeZero n] {U : Config n} {β : ℝ}
    (hg : Magnetic.gaugeDensity β U ≠ 0) :
    star (Magnetic.overlap U) * Magnetic.overlap U = Magnetic.overlap U * star (Magnetic.overlap U) := by
  obtain ⟨sa, sq⟩ := Recon.Flux.fluxUnitary n β U hg
  unfold Magnetic.overlap
  rw [star_smul, star_add, star_one, star_mul, actual_chir_star, sa]
  rw [show star (1/2 : ℂ) = 1/2 by norm_num]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_add, add_mul, one_mul, mul_one]
  simp only [mul_assoc, ← mul_assoc chir chir, actual_chir_sq, one_mul, mul_one, sq]
  rw [← mul_assoc (polarity (Magnetic.wilsonH U)) (polarity (Magnetic.wilsonH U)) chir,
    sq, one_mul, actual_chir_sq]
  abel_nf

theorem identity_flux_unit (g : Geometry) :
    IsUnit (Magnetic.overlap (identityConfig g.n)) := by
  let U := identityConfig g.n
  let W := frame U
  let X := W.H0
  let H := Magnetic.wilsonH U
  let Z := slack H
  let B := binMatrix Z
  have hg : Magnetic.gaugeDensity 0 U ≠ 0 := (identity_flux_density 0).ne'
  have hz : ‖Z‖ < 1 := (slack_bound hg).trans_lt (by norm_num)
  have hH : H^2 = star X * X := by rw [pow_two]; exact W.H_square
  have hZ : star Z = Z := by
    unfold Z slack
    have hHs : star H = H := W.H_star
    rw [star_sub, star_one, star_smul, star_pow, hHs, show star (1/256 : ℂ) = 1/256 by norm_num]
  have hBs : star B = B := binMatrix_selfadjoint Z hz hZ
  have tc : ∀ μ ν, Commute (W.T μ) (W.T ν) := identity_flux_commute
  have hnorm : Commute X (star X) := wilson_normal W tc
  have hXs : Commute (star X) B := binMatrix_commute_of Z (star X) hz (by
    dsimp [Z, slack]
    rw [hH]
    exact (Commute.one_right _).sub_right (((Commute.refl _).mul_right hnorm.symm).smul_right _))
  have hD : Magnetic.overlap U = (1/2 : ℂ) • (1 + (1/16 : ℂ) • (X * B)) := by
    change (1/2 : ℂ) • (1 + chir * ((1/16 : ℂ) • H * B)) = _
    rw [← mul_assoc, mul_smul_comm, show chir * H = X by
      change chir * (chir * X) = X
      rw [← mul_assoc, actual_chir_sq, one_mul], smul_mul_assoc]
  have ha : X - star X = (2 : ℂ) • kinetic W := by
    unfold X
    rw [parts W, star_add, wilsonEven_star, kinetic_star]
    module
  have hd : Magnetic.overlap U - star (Magnetic.overlap U) =
      ((1/16 : ℂ) • (1 : Op g.n)) * kinetic W * B := by
    rw [hD, star_smul, star_add, star_one, star_smul, star_mul, hBs, show star (1/2 : ℂ) = 1/2 by norm_num,
      show star (1/16 : ℂ) = 1/16 by norm_num, ← hXs.eq, ← smul_sub, add_sub_add_left_eq_sub,
      ← smul_sub, ← sub_mul, ha]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
    module
  apply normal_unit_of_difference _ (magnetic_normal hg)
  rw [hd]
  have hu := kinetic_unit W tc g.even (fixed_period_zero g.lower)
  exact ((matrix_scalar_unit (1/16) (by norm_num)).mul hu).mul (binMatrix_unit Z hz)

#print axioms PhysicalSector.magnetic_normal
#print axioms PhysicalSector.identity_flux_unit
end PhysicalSector
