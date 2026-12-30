import EnergyClaim

/-!
# Dyadic weights with total mass one
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.SlowEdge
variable {T : Theory}

def weight (n : ℕ) : ℝ≥0∞ := (1 - (2:ℝ≥0∞)⁻¹) * ((2:ℝ≥0∞)⁻¹)^n

theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  have h : (2:ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
  exact pos_iff_ne_zero.mpr (mul_ne_zero (tsub_pos_of_lt h).ne' (pow_ne_zero n (ENNReal.inv_ne_zero.mpr (by finiteness))))

theorem weight_total : ∑' n, weight n = 1 := by
  unfold weight
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h : (2:ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
  exact ENNReal.mul_inv_cancel (tsub_pos_of_lt h).ne' (ne_of_lt (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top))

theorem weight_finite (n : ℕ) : weight n ≠ ⊤ := by
  have h : weight n ≤ ∑' i, weight i := ENNReal.le_tsum n
  rw [weight_total] at h
  exact ne_of_lt (h.trans_lt ENNReal.one_lt_top)

#print axioms GoT.SlowEdge.weight
#print axioms GoT.SlowEdge.weight_pos
#print axioms GoT.SlowEdge.weight_total
#print axioms GoT.SlowEdge.weight_finite
end GoT.SlowEdge
