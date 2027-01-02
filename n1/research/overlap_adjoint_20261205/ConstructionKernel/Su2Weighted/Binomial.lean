import Su2Weighted.Hamiltonian

/-! Summable matrix binomial series and a volume-independent bound on its first variation by a scalar recurrence. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open ActualU1PolarityConvergenceU01

theorem recurrence {u : ℕ → ℝ} (hu : Summable u) (hz : u 0 = 0) {r : ℝ}
    (hs : ∀ k : ℕ, u (k+1) ≤ r * (1023/1024:ℝ)^k + (1023/1024) * u k) :
    ∑' k, u k ≤ 1048576 * r := by
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1023/1024)
    (by norm_num : (1023/1024:ℝ)<1)
  have h := ((summable_nat_add_iff 1).mpr hu).tsum_le_tsum hs
    ((hg.mul_left r).add (hu.mul_left (1023/1024)))
  rw [(hg.mul_left r).tsum_add (hu.mul_left (1023/1024)), hg.tsum_mul_left,
    hu.tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
  linarith [hu.tsum_eq_zero_add]

variable [NeZero n]

theorem geom (A : Op n) (ha : ‖A‖ ≤ 1023/1024) (k : ℕ) :
    ‖A^k‖ ≤ (1023/1024:ℝ)^k :=
  (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) ha _)

omit [NeZero n] in
theorem coeff_bound (A : Op n) (k : ℕ) : ‖(signCoeff k : ℂ) • A‖ ≤ ‖A‖ := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (signCoeff_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (signCoeff_le_one _)

theorem binomial_sum (A : Op n) (ha : ‖A‖ ≤ 1023/1024) :
    Summable (fun k : ℕ => (signCoeff k : ℂ) • A^k) ∧
    ‖∑' k : ℕ, (signCoeff k : ℂ) • A^k‖ ≤ 1024 := by
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1023/1024)
    (by norm_num : (1023/1024:ℝ)<1)
  have h (k : ℕ) := (coeff_bound (A^k) k).trans (geom A ha k)
  have hs : Summable (fun k : ℕ => (signCoeff k : ℂ) • A^k) :=
    Summable.of_norm_bounded _ hg h
  refine ⟨hs,(norm_tsum_le_tsum_norm hs.norm).trans ((hs.norm.tsum_le_tsum h hg).trans ?_)⟩
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem binomial_change (A B : Op n) (ha : ‖A‖ ≤ 1023/1024) (hb : ‖B‖ ≤ 1023/1024) :
    ‖(∑' k : ℕ, (signCoeff k : ℂ) • A^k) - ∑' k : ℕ, (signCoeff k : ℂ) • B^k‖ ≤
      1048576 * ‖A-B‖ := by
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1023/1024)
    (by norm_num : (1023/1024:ℝ)<1)
  have hp : Summable (fun k : ℕ => ‖A^k-B^k‖) :=
    ((Summable.of_norm_bounded _ hg (geom A ha)).sub
     (Summable.of_norm_bounded _ hg (geom B hb))).norm
  have hd := (binomial_sum A ha).1.sub (binomial_sum B hb).1
  rw [← (binomial_sum A ha).1.tsum_sub (binomial_sum B hb).1]
  apply (norm_tsum_le_tsum_norm hd.norm).trans
  apply (hd.norm.tsum_le_tsum _ hp).trans
  · apply recurrence hp (by simp)
    intro k
    rw [pow_succ',pow_succ',
      show A * A^k - B * B^k = (A-B)*A^k + B*(A^k-B^k) by noncomm_ring]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (geom A ha k) (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))))
  intro k
  dsimp only
  rw [← smul_sub]
  exact coeff_bound _ _

end XuGap.Su2Construction.Weighted
end
