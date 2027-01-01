import B7ActualOriginalMagneticQuat432
import XuGap.ActualU2ChargeOrientation

/-! # The leaf `FluxNonneg` from the sign of the Pfaffian at one gauge field

Where the gauge weight is not zero, `1 - D` is a contraction for the overlap operator `D` of P (`FluxUnitary`). So `m + (1 - m) D` is invertible for
`0 < m ≤ 1`. At `m = 1` the matrix is the charge matrix as for A, where upstream proved the sign. The Pfaffian is real and continuous in `m`. -/

noncomputable section
set_option maxHeartbeats 3000000
open MeasureTheory LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag.RealWords LatticeDag.Exchange
open scoped Matrix Matrix.Norms.L2Operator

namespace Recon.Flux

/-- The sign of the Wilson operator of P is a hermitian unitary matrix. -/
def FluxUnitary : Prop := ∀ (n : ℕ) [NeZero n] (β : ℝ) (U : Config n), Magnetic.gaugeDensity β U ≠ 0 →
  star (polarity (Magnetic.wilsonH U)) = polarity (Magnetic.wilsonH U) ∧ polarity (Magnetic.wilsonH U) * polarity (Magnetic.wilsonH U) = 1

/-- The overlap operator of P is symmetric for the charge form. -/
def FluxBilinear : Prop := ∀ (n : ℕ) [NeZero n] (β : ℝ) (U : Config n), Magnetic.gaugeDensity β U ≠ 0 →
  (Magnetic.overlap U)ᵀ * charge = charge * Magnetic.overlap U

def FluxSign : Prop := ∀ (g : Geometry) (β : ℝ) (U : Config g.n), Magnetic.gaugeDensity β U ≠ 0 → 0 ≤ (Magnetic.berezin U 0 1).re

open XuGap.ActualU2VacuumSign XuGap.ActualU2SpinReality XuGap.ActualU2AdmittedSkew XuGap.ActualU2GaugeMass XuGap.ActualU2JDet XuGap.ActualU2PfaffianReal XuGap.ActualU2PfaffianCongruence XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial XuGap.ActualU1MatrixSpectralU01 XuGap.ActualU1SourceWellDefinedU01

variable {n:ℕ} [NeZero n] in
theorem binMatrix_selfadjoint (Z:Op n) (h:‖Z‖<1) (hz:star Z=Z) : star (binMatrix Z)=binMatrix Z := by
  have hs := (binMatrix_abs_summable Z h).of_norm.hasSum
  let s : Set (Op n) := {B | star B=B}
  have hc : IsClosed s := isClosed_eq continuous_star continuous_id
  apply hc.mem_of_tendsto hs
  apply Filter.Eventually.of_forall
  intro t
  change star (∑ k ∈ t, (signCoeff k:ℂ) • Z^k)=∑ k ∈ t, (signCoeff k:ℂ) • Z^k
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [star_smul,star_pow,hz,show star (signCoeff k:ℂ)=(signCoeff k:ℂ) from Complex.conj_ofReal _]

theorem fluxUnitary : FluxUnitary := by
  intro n _ β U h
  set H : Op n := Magnetic.wilsonH U with hH
  have hs : star H = H := (LatticeDag.Periodic.frame U).H_star
  have z1 : ‖slack H‖ < 1 := (LatticeDag.Periodic.slack_bound h).trans_lt (by norm_num)
  have hz : star (slack H) = slack H := by
    unfold slack
    rw [star_sub, star_one, star_smul, star_pow, hs]
    norm_num
  have hb := binMatrix_selfadjoint (slack H) z1 hz
  have hc : Commute H (binMatrix (slack H)) := binMatrix_commute_of _ H z1 (by
    change H * (1 - (1/256 : ℂ) • H ^ 2) = (1 - (1/256 : ℂ) • H ^ 2) * H
    simp only [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
    rw [((Commute.refl H).pow_right 2).eq])
  constructor
  · change star (((1/16 : ℂ) • H) * binMatrix (slack H)) = ((1/16 : ℂ) • H) * binMatrix (slack H)
    rw [star_mul, star_smul, hs, hb, mul_smul_comm, smul_mul_assoc, hc.eq]
    norm_num
  · change (((1/16 : ℂ) • H) * binMatrix (slack H)) * (((1/16 : ℂ) • H) * binMatrix (slack H)) = 1
    have e : (1/256 : ℂ) • H ^ 2 = 1 - slack H := by unfold slack; abel
    calc _ = ((1/256 : ℂ) • H ^ 2) * (binMatrix (slack H) * binMatrix (slack H)) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, pow_two, mul_assoc]
          rw [← mul_assoc (binMatrix (slack H)) H, ← hc.eq, mul_assoc]
          norm_num
      _ = binMatrix (slack H) * binMatrix (slack H) * (1 - slack H) := by
          rw [e]
          have q : Commute (slack H) (binMatrix (slack H)) := binMatrix_commute_of _ _ z1 (Commute.refl _)
          exact (((Commute.one_left _).sub_left q).mul_right ((Commute.one_left _).sub_left q)).eq
      _ = 1 := binMatrix_square_mul _ z1

theorem fluxBilinear : FluxBilinear := by
  intro n _ β U h
  let S : Op n := polarity (Magnetic.wilsonH U)
  have q : S ∈ quat n := by
    have hZ : slack (Magnetic.wilsonH U) ∈ quat n := sub_mem (one_mem _) (quat_scale (by norm_num) (pow_mem (quat_H U) 2))
    refine mul_mem (quat_scale (by norm_num) (quat_H U)) ?_
    have hs := (binMatrix_abs_summable _ ((LatticeDag.Periodic.slack_bound h).trans_lt (by norm_num))).of_norm.hasSum
    exact quat_closed.mem_of_tendsto hs (.of_forall fun t => sum_mem fun k _ => quat_smul _ (pow_mem hZ k))
  have hs : Sᵀ * J = J * S := by
    have e : S.map (starRingEnd ℂ) = Sᵀ := by
      exact congrArg Matrix.transpose (fluxUnitary n β U h).1
    rw [← e]; exact quat_iff.1 q
  change ((1/2 : ℂ) • (1 + chir * S))ᵀ * charge = charge * ((1/2 : ℂ) • (1 + chir * S))
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, chir_transpose, smul_mul_assoc, mul_smul_comm,
    add_mul, mul_add, one_mul, mul_one]
  congr 2
  rw [charge_eq]
  calc
    _ = -(Sᵀ * (chir * J * chir)) := by simp [mul_assoc]
    _ = -(Sᵀ * J) := by rw [chir_J_commute, mul_assoc, actual_chir_sq, mul_one]
    _ = -(J * S) := by rw [hs]
    _ = _ := by simp only [neg_mul, mul_assoc]; rw [← mul_assoc chir chir, actual_chir_sq, one_mul]

/-- The Pfaffian of P at one gauge field. -/
def vac {n : ℕ} [NeZero n] (U : Config n) (m : ℝ) : ℂ := pfaffianOrdered (slotCount n) (orderedMatrix (Magnetic.majorana U m))

theorem vac_im {n : ℕ} [NeZero n] {β : ℝ} {U : Config n} (h : Magnetic.gaugeDensity β U ≠ 0) (m : ℝ) : (vac U m).im = 0 := by
  have hh : star (vac U m) = vac U m := by
    apply pf_real_even (slotCount_even n) _ (orderedMatrix J) ordered_J_det
    rw [← ordered_conj, magnetic_conj h, ordered_mul, ordered_mul, ordered_transpose]
  exact Complex.conj_eq_iff_im.1 hh

theorem vac_continuous {n : ℕ} [NeZero n] (U : Config n) : Continuous fun m : ℝ => vac U m := by
  unfold vac pfaffianOrdered
  apply orderedWord_continuous
  · unfold orderedMatrix Magnetic.majorana Magnetic.massive
    fun_prop
  · exact continuous_const

theorem complement_norm (hu : FluxUnitary) {n : ℕ} [NeZero n] {β : ℝ} {U : Config n} (h : Magnetic.gaugeDensity β U ≠ 0) :
    ‖(1 : Op n) - Magnetic.overlap U‖ ≤ 1 := by
  let V : Op n := chir * polarity (Magnetic.wilsonH U)
  have hV : ‖V‖ = 1 := unitary_norm V (by
    change star (chir * polarity (Magnetic.wilsonH U)) * (chir * polarity (Magnetic.wilsonH U)) = 1
    rw [star_mul, (hu n β U h).1, actual_chir_star, mul_assoc, ← mul_assoc chir chir, actual_chir_sq, one_mul, (hu n β U h).2])
  have he : 1 - Magnetic.overlap U = (1/2 : ℂ) • (1 - V) := by
    change 1 - (1/2 : ℂ) • (1 + V) = _
    module
  rw [he, norm_smul, show ‖(1/2 : ℂ)‖ = 1/2 by norm_num]
  have hh := norm_sub_le (1 : Op n) V
  rw [norm_one, hV] at hh
  linarith

theorem vac_ne (hu : FluxUnitary) (hb : FluxBilinear) {n : ℕ} [NeZero n] {β : ℝ} {U : Config n} (h : Magnetic.gaugeDensity β U ≠ 0)
    {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hc : pfaffianOrdered (slotCount n) (orderedMatrix (charge (n := n))) ≠ 0) : vac U m ≠ 0 := by
  let Z : Op n := ((1 - m : ℝ) : ℂ) • (1 - Magnetic.overlap U)
  have hz : ‖Z‖ < 1 := by
    dsimp [Z]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc _ ≤ (1 - m) * 1 := mul_le_mul_of_nonneg_left (complement_norm hu h) (by linarith)
      _ < _ := by linarith
  have he : Magnetic.massive U m = 1 - Z := by
    dsimp [Magnetic.massive, Z]
    module
  have hzb : Zᵀ * charge = charge * Z := by
    change (((1-m:ℝ):ℂ) • (1-Magnetic.overlap U))ᵀ * charge = charge * (((1-m:ℝ):ℂ) • (1-Magnetic.overlap U))
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one,
      hb n β U h]
  have hcong := binMatrix_congr_to_C charge Z hz hzb
  have H := pf_congr_even (slotCount_even n) (orderedMatrix (Magnetic.majorana U m)) (orderedMatrix (binMatrix Z))
  rw [← ordered_transpose, ← ordered_mul, ← ordered_mul, Magnetic.majorana, he, hcong] at H
  intro hp
  unfold vac Magnetic.majorana at hp
  rw [he] at hp
  rw [hp, mul_zero] at H
  exact hc H


end Recon.Flux
#print axioms Recon.Flux.fluxUnitary
#print axioms Recon.Flux.fluxBilinear
#print axioms Recon.Flux.vac_ne
