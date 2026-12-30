import PhysicalSector.Invertible
import XuGap.ActualU2EndpointBridge

/-! The orientation is fixed by the same ordered charge Pfaffian as for A.
Following ActualU2EndpointBridge, make a small positive mass change at one
fixed link field. The intertwiner follows directly from the charge form. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianReal XuGap.ActualU2VacuumSign XuGap.ActualU2EndpointBridge
open Recon.Flux
namespace PhysicalSector

theorem flux_vacuum_nonzero (g : Geometry) {β : ℝ} {U : Config g.n}
    (h : Magnetic.gaugeDensity β U ≠ 0) (hd : IsUnit (Magnetic.overlap U)) :
    Recon.Flux.vac U 0 ≠ 0 := by
  let D := Magnetic.overlap U
  obtain ⟨u, hu⟩ := hd
  let R : Op g.n := ↑(u⁻¹)
  have hDR : D * R = 1 := by
    change Magnetic.overlap U * (↑(u⁻¹) : Op g.n) = 1
    rw [← hu, ← Units.val_mul, mul_inv_cancel]; rfl
  let K : Op g.n := R * (1-D)
  let m : ℝ := 1 / (2 * (1 + ‖K‖))
  have hm : 0 < m := by dsimp [m]; positivity
  have hm1 : m ≤ 1 := by
    dsimp [m]
    apply (div_le_one (by positivity)).2
    linarith [norm_nonneg K]
  let Z : Op g.n := (-m : ℝ) • K
  have hz : ‖Z‖ < 1 := by
    dsimp [Z]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hm.le]
    dsimp [m]
    rw [one_div, inv_mul_eq_div]
    apply (div_lt_one (by positivity)).2
    linarith [norm_nonneg K]
  have dz : D * Z = (-m : ℝ) • (1-D) := by
    unfold Z K
    rw [mul_smul_comm, ← mul_assoc, hDR, one_mul]
  have e : Magnetic.massive U m = D * (1-Z) := by
    change (m : ℂ) • (1 : Op g.n) + ((1-m : ℝ) : ℂ) • D = _
    rw [mul_sub, mul_one, dz]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  let C : Op g.n := Magnetic.majorana U 0
  have hc : C = charge * D := by simp [C, Magnetic.majorana, Magnetic.massive, D]
  have bil : Dᵀ * charge = charge * D := fluxBilinear _ β U h
  have hzb : Zᵀ * C = C * Z := by
    calc Zᵀ * C = (D * Z)ᵀ * charge := by
            rw [hc, ← bil, Matrix.transpose_mul, mul_assoc]
      _ = charge * (D * Z) := by
            rw [dz, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one,
              smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, bil]
      _ = C * Z := by rw [hc, mul_assoc]
  have hmC : Magnetic.majorana U m = C * (1-Z) := by rw [Magnetic.majorana, e, hc, mul_assoc]
  have H := pf_congr_even (slotCount_even g.n) (orderedMatrix (C * (1-Z))) (orderedMatrix (binMatrix Z))
  rw [← ordered_transpose, ← ordered_mul, ← ordered_mul, binMatrix_congr_to_C C Z hz hzb, ← hmC] at H
  change Recon.Flux.vac U 0 = (orderedMatrix (binMatrix Z)).det * Recon.Flux.vac U m at H
  have hp := XuGap.ActualU2ChargeOrientation.actual_reference_charge_positive g
  rw [H]
  exact mul_ne_zero (binMatrix_det_nonzero Z hz)
    (vac_ne fluxUnitary fluxBilinear h hm hm1 (fun h0 => by simp [h0] at hp))

theorem flux_empty {n : ℕ} [NeZero n] (U : Config n) (m : ℝ) :
    Magnetic.berezin U m 1 = Recon.Flux.vac U m := by
  rw [LatticeDag.Exchange.magnetic_eq]
  exact (LatticeDag.Exchange.berezinOf_mon _ []).trans (by
    unfold Recon.Flux.vac pfaffianOrdered; congr 1; funext j; exact j.elim0)

theorem flux_flat_positive (g : Geometry) :
    0 < (Magnetic.berezin (identityConfig g.n) 0 1).re := by
  have h : Magnetic.gaugeDensity 0 (identityConfig g.n) ≠ 0 := (identity_flux_density 0).ne'
  apply lt_of_le_of_ne (fluxSign_of fluxUnitary fluxBilinear g 0 _ h)
  rw [flux_empty]
  intro z
  exact flux_vacuum_nonzero g h (identity_flux_unit g) (Complex.ext z.symm (vac_im h 0))

#print axioms PhysicalSector.flux_vacuum_nonzero
#print axioms PhysicalSector.flux_empty
#print axioms PhysicalSector.flux_flat_positive
end PhysicalSector
