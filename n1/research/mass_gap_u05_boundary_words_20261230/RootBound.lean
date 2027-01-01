import BoundaryWords.ReferenceBall

/-! The row cost of the binomial frame is the inverse square root of the reference mass. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}

theorem norm_bin_le (Z : Op n) (a : ‖Z‖ ≤ s) (b : s < 1) :
    ‖binMatrix Z‖ ≤ bin s := by
  have l := (norm_nonneg _).trans a
  have g := binMatrix_abs_summable Z (a.trans_lt b)
  have f := (bin_summable s (by rwa [Real.norm_of_nonneg l])).of_norm
  refine (norm_tsum_le_tsum_norm g).trans (g.tsum_le_tsum (fun k => ?_) f)
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (c_nn k)]
  exact mul_le_mul_of_nonneg_left ((norm_pow_le Z k).trans
    (pow_le_pow_left₀ (norm_nonneg _) a k)) (c_nn k)

theorem root_bound (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    ‖frame U m‖ ≤ (Real.sqrt m)⁻¹ := by
  have a : 0 ≤ 1-m := by linarith
  have g : 1-m < 1 := by linarith
  refine (norm_bin_le _ (in_ball h b) g).trans_eq ?_
  rw [← Real.sqrt_sq (bin_nonneg _ a),bin_sq _ a g,sub_sub_cancel,Real.sqrt_inv]

theorem root2_bound (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    ‖frame U m‖ * ‖frame U m‖ ≤ m⁻¹ := by
  have q := root_bound h p b
  calc
    _ ≤ (Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹ := mul_self_le_mul_self (norm_nonneg _) q
    _ = _ := by rw [← mul_inv,Real.mul_self_sqrt p.le]

#print axioms BoundaryWords.norm_bin_le
#print axioms BoundaryWords.root_bound
#print axioms BoundaryWords.root2_bound

end BoundaryWords
end
