import Su2Construction.Range
import XuGap.ActualU2VacuumSign

/-! The numerical operator estimate uses only the original admission
constants. The bound holds in the full spin, site and color operator norm. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1PolarityConvergenceU01 ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem entry_bound (A : Op n) (i j : Slot n) : ‖A i j‖ ≤ ‖A‖ := by
  let e := EuclideanSpace.single j (1:ℂ)
  have h := Matrix.l2_opNorm_mulVec A e
  have h₁ := (PiLp.norm_apply_le ((EuclideanSpace.equiv _ ℂ).symm (A *ᵥ e)) i).trans h
  change ‖(A *ᵥ Pi.single j (1:ℂ)) i‖ ≤ ‖A‖ * ‖EuclideanSpace.single j (1:ℂ)‖ at h₁
  simpa [Matrix.mulVec_single] using h₁

theorem grading_norm : ‖chir (n := n)‖ = 1 :=
  ActualU1MatrixSpectralU01.unitary_norm _ (by rw [chir_star,chir_sq])

theorem charge_norm : ‖charge (n := n)‖ = 1 := by
  apply ActualU1MatrixSpectralU01.unitary_norm
  have he : star (charge (n := n)) = -charge := by
    change ((charge (n := n)).map star)ᵀ = _
    rw [ActualU2VacuumSign.charge_real,ActualU2SpinReality.charge_transpose]
  rw [he,charge_inverse]

theorem scalar_tail (H : Op n) (h : ‖slack H‖ ≤ 1023/1024) (L : ℕ) :
    ‖(∑' j : ℕ, (signCoeff j : ℂ) • (slack H)^j) -
      ∑ j ∈ Finset.range L, (signCoeff j : ℂ) • (slack H)^j‖ ≤
      1024 * (1023/1024:ℝ)^L := by
  let w := fun j : ℕ => (signCoeff j : ℂ) • (slack H)^j
  let q : ℝ := 1023/1024
  have hq : 0 ≤ q := by norm_num [q]
  have h₁ : q < 1 := by norm_num [q]
  have hw (j : ℕ) : ‖w j‖ ≤ q^j := by
    unfold w
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (signCoeff_nonneg j)]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (signCoeff_le_one j)).trans
      (norm_pow_le _ _)).trans (pow_le_pow_left₀ (norm_nonneg _) h _)
  have hqsum := summable_geometric_of_lt_one hq h₁
  have hs : Summable w := Summable.of_norm_bounded _ hqsum hw
  have ht (j : ℕ) : ‖w (j+L)‖ ≤ q^j*q^L := by rw [← pow_add]; exact hw _
  have hnorm := Summable.of_nonneg_of_le (fun j => norm_nonneg (w (j+L))) ht (hqsum.mul_right (q^L))
  change ‖(∑' j, w j) - ∑ j ∈ Finset.range L, w j‖ ≤ 1024 * q^L
  rw [← hs.sum_add_tsum_nat_add L,add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hnorm).trans
    ((hnorm.tsum_le_tsum ht (hqsum.mul_right (q^L))).trans ?_)
  rw [tsum_mul_right,tsum_geometric_of_lt_one hq h₁]
  norm_num [q]

theorem overlap_tail (β : ℝ) (U : Config n) (h : gaugeDensity β U ≠ 0) (L : ℕ) :
    ‖overlap U - partialOverlap L U‖ ≤ 256 * (1023/1024:ℝ)^L := by
  have ht := scalar_tail _ (actual_slack_admitted β U h) L
  have hH : ‖(1/16:ℂ) • wilsonH U‖ ≤ (1/2:ℝ) := by
    have hm := actual_wilson_norm_bound β U h
    have hn : ‖wilsonH U‖ ≤ 8 := by nlinarith
    rw [norm_smul]
    norm_num
    linarith
  unfold overlap polarity partialOverlap
  rw [← smul_sub,add_sub_add_left_eq_sub,← mul_sub,← mul_sub,norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)).trans ?_
  rw [grading_norm,one_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul hH ht (norm_nonneg _) (by norm_num))) (norm_nonneg _)).trans ?_
  norm_num
  linarith

theorem kernel_tail (β m : ℝ) (U : Config n) (h : gaugeDensity β U ≠ 0) (L : ℕ) :
    ‖majoranaMatrix U m - partialKernel L U m‖ ≤ |1-m| * (256 * (1023/1024:ℝ)^L) := by
  change ‖charge * ((m:ℂ) • (1:Op n) + ((1-m:ℝ):ℂ) • overlap U) -
      charge * ((m:ℂ) • (1:Op n) + ((1-m:ℝ):ℂ) • partialOverlap L U)‖ ≤ _
  rw [← mul_sub,add_sub_add_left_eq_sub,← smul_sub]
  refine (norm_mul_le _ _).trans ?_
  rw [charge_norm,one_mul,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (overlap_tail β U h L) (abs_nonneg _)

end XuGap.Su2Construction
end
