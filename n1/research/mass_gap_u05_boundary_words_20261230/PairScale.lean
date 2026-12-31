import BoundaryWords.RowBounds

/-! Homogeneity in the paired slots of the original alternating sum, at every degree. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords
variable {N k : ℕ} {M D T X : Kernel N} {w : Fin k → Fin N}
variable {i j b : Fin N} {r B : ℝ}
variable [NeZero N]

theorem scaled_pairs (z : ℂ) (M : Kernel N) (k r : ℕ) (p : SlotPerm N) :
    pairs (z • M) k r p = z^r * pairs M k r p := by
  simp [pairs,Finset.prod_mul_distrib]

theorem rows_scale (z : ℂ) (M X : Kernel N) (w : Fin k → Fin N) :
    rowsEval (z • M) X w = z^((N-k)/2) * rowsEval M X w := by
  unfold rowsEval
  by_cases p : k ≤ N ∧ (N-k)%2 = 0
  · have eq : k + 2*((N-k)/2) = N := by omega
    rw [ordered_balance _ _ eq,ordered_balance _ _ eq,← mul_div_assoc]
    simp only [alternate,Finset.mul_sum,integrand,scaled_pairs]
    refine congrArg (· / _) (Finset.sum_congr rfl fun π _ => ?_)
    ring
  · simp [word_empty_degree _ _ p]

omit [NeZero N] in
theorem skew_scale (z : ℂ) (s : Skew M) : Skew (z • M) := by
  intro i j
  simp [s i j]

omit [NeZero N] in
theorem shrink (h : 0 < r) (b : ‖M‖ ≤ r) : ‖(r : ℂ)⁻¹ • M‖ ≤ 1 := by
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
  exact (inv_mul_le_iff₀ h).mpr (by simpa)

#print axioms BoundaryWords.scaled_pairs
#print axioms BoundaryWords.rows_scale
#print axioms BoundaryWords.skew_scale
#print axioms BoundaryWords.shrink

end BoundaryWords
end
