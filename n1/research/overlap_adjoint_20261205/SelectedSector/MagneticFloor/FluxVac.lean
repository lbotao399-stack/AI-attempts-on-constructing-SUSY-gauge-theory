import SelectedSector.FluxOverlap
import XuGap.ActualU2EndpointBridge

/-! The ordered massless Pfaffian at a fixed field. Use the binomial
congruence of ActualU2EndpointBridge at the same magnetic field at
both masses, with the original ordering of the slots. -/
noncomputable section
open Set Filter Topology MeasureTheory LatticeGap
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU1WilsonGapAlgebraU01
open ActualU1BlockShiftU01 ActualU1AdjointAlgebraU01 ActualU2GaugeMass ActualU2APShiftPower
open LatticeDag.Periodic
variable {n : ℕ} [NeZero n]

open ActualU2SpinReality ActualU2VacuumSign ActualU2PfaffianBinomial
open ActualU2EndpointBridge ActualU2ChargeOrientation
open LatticeDag.Exchange

theorem flux_bilinear (β:ℝ) (U:Config n) (h:Magnetic.gaugeDensity β U≠0) (m:ℝ) :
    (Magnetic.massive U m)ᵀ*charge=charge*Magnetic.massive U m := by
  unfold Magnetic.massive
  rw [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,Matrix.transpose_one,
    add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,one_mul,mul_one,
    Recon.Flux.fluxBilinear n β U h]

theorem flux_skew (β:ℝ) (U:Config n) (h:Magnetic.gaugeDensity β U≠0) (m:ℝ) :
    (Magnetic.majorana U m)ᵀ= -Magnetic.majorana U m := by
  unfold Magnetic.majorana
  rw [Matrix.transpose_mul,charge_transpose,mul_neg,flux_bilinear β U h]

theorem flux_vac_nonzero (g:Geometry) (β:ℝ) (U:Config g.n)
    (h:Magnetic.gaugeDensity β U≠0) (hu:IsUnit (Magnetic.overlap U)) : Recon.Flux.vac U 0≠0 := by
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
  have hcsk : Cᵀ= -C := flux_skew β U h 0
  have hmC : Magnetic.majorana U m=C*(1-Z) := by unfold Magnetic.majorana; rw [he,hc,mul_assoc]
  have hmCsk : (C*(1-Z))ᵀ= -(C*(1-Z)) := by rw [←hmC,flux_skew β U h m]
  have hCZ : (C*Z)ᵀ= -(C*Z) := by
    rw [show C*Z=C-C*(1-Z) by rw [mul_sub,mul_one]; abel,Matrix.transpose_sub,hcsk,hmCsk]
    abel
  have hzb : Zᵀ*C=C*Z := by
    rw [Matrix.transpose_mul,hcsk,mul_neg,neg_inj] at hCZ
    exact hCZ
  have H := pf_congr_even (slotCount_even g.n) (orderedMatrix (C*(1-Z))) (orderedMatrix (binMatrix Z))
  rw [←ordered_transpose,←ordered_mul,←ordered_mul,binMatrix_congr_to_C C Z hz hzb,←hmC] at H
  change Recon.Flux.vac U 0=(orderedMatrix (binMatrix Z)).det*Recon.Flux.vac U m at H
  have hc' := actual_reference_charge_positive g
  have hcn : pfaffianOrdered (slotCount g.n) (orderedMatrix (charge (n := g.n))) ≠ 0 :=
    fun hv => by simp [hv] at hc'
  rw [H]
  exact mul_ne_zero (binMatrix_det_nonzero Z hz)
    (Recon.Flux.vac_ne Recon.Flux.fluxUnitary Recon.Flux.fluxBilinear h hm hm1 hcn)

theorem flux_flat_pos (g : Geometry) : 0 < (Magnetic.berezin (identityConfig g.n) 0 1).re := by
  let β : ℝ := 0
  have hg : Magnetic.gaugeDensity β (identityConfig g.n) ≠ 0 := (flux_identity_density β).ne'
  refine lt_of_le_of_ne
    (Recon.Flux.fluxSign_of Recon.Flux.fluxUnitary Recon.Flux.fluxBilinear g β _ hg) ?_
  have e : Magnetic.berezin (identityConfig g.n) 0 1 = Recon.Flux.vac (identityConfig g.n) 0 := by
    rw [magnetic_eq]
    exact (berezinOf_mon _ []).trans (by unfold Recon.Flux.vac pfaffianOrdered; congr 1; funext j; exact j.elim0)
  rw [e]
  intro h
  exact flux_vac_nonzero g β _ hg (flux_overlap_unit g) (Complex.ext h.symm (Recon.Flux.vac_im hg 0))

#print axioms XuGap.SelectedSector.flux_bilinear
#print axioms XuGap.SelectedSector.flux_skew
#print axioms XuGap.SelectedSector.flux_vac_nonzero
#print axioms XuGap.SelectedSector.flux_flat_pos
end XuGap.SelectedSector
