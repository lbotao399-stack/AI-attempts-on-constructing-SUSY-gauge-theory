import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Packet181 scalar difference at fixed common center. The actual physical
per-level difference estimate is a premise; the finite cutoff summation
below pays both common-level and microscopic-only scalar changes with
a constant independent of the retained birth and the top cutoff. -/
namespace Paper
open scoped BigOperators Topology
noncomputable section

theorem actualPaperPacket181ScalarLoss432
    (L : ℝ) (hL : 1 < L) (t T : ℕ) :
    (∑ j ∈ Finset.range T,
        (L^(-(11:ℝ)/25))^j * (L^(-(1:ℝ)/20))^(t-1-j)) ≤
      (L^(-(1:ℝ)/20))^(t-1) / (1-L^(-(39:ℝ)/100)) := by
  let q := L^(-(1:ℝ)/20)
  let r := L^(-(39:ℝ)/100)
  have hLp : 0 < L := by linarith
  have hq0 : 0 ≤ q := (Real.rpow_pos_of_pos hLp _).le
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num)
  have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos hLp _).le
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num)
  have hqr : L^(-(11:ℝ)/25) = q*r := by
    dsimp [q,r]
    rw [← Real.rpow_add hLp]
    congr 1
    norm_num
  change (∑ j ∈ Finset.range T, (L^(-(11:ℝ)/25))^j*q^(t-1-j)) ≤
    q^(t-1)/(1-r)
  rw [hqr]
  calc
    _ ≤ ∑ j ∈ Finset.range T, q^(t-1)*r^j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_pow, mul_right_comm, ← pow_add]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hq0 hq1.le (by omega))
        (pow_nonneg hr0 _)
    _ = q^(t-1)*(∑ j ∈ Finset.range T,r^j) := by rw [Finset.mul_sum]
    _ ≤ q^(t-1) * (1/(1-r)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq0 _)
      rw [one_div, ← tsum_geometric_of_lt_one hr0 hr1]
      exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun i hi => pow_nonneg hr0 i)
    _ = _ := by ring

end
end Paper
#print axioms Paper.actualPaperPacket181ScalarLoss432
