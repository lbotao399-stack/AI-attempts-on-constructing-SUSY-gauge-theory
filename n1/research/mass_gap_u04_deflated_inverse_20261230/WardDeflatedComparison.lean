import XuGap.WardDeflatedRankProduct

/-!
# Price the retained determinant using only the original inverse
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

theorem point_lower (ha : ∀ i, 0 < levels A i) (b : ℝ) (q : ℕ)
    {z : ℝ} (hz : 0 ≤ z) (hl : totalThrough (slots A b) q ≤ z^8) :
    reference A 2 q b ≤ z * pressure A 2 0 := by
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (mul_nonneg hz (pressure_nonneg _ _ _))
  rw [mul_pow,← through_quotient _ ha]
  exact mul_le_mul_of_nonneg_right hl (pow_nonneg (pressure_nonneg _ _ _) _)

theorem point_upper (ha : ∀ i, 0 < levels A i) (b : ℝ) (q : ℕ)
    {c z : ℝ} (hc : 0 ≤ c) (hu : z^8 ≤ totalThrough (slots A b) q * c^8) :
    z * pressure A 2 0 ≤ c * reference A 2 q b := by
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (mul_nonneg hc (reference_nn _ _ _ _))
  rw [mul_pow,mul_pow,← through_quotient _ ha,← mul_assoc,mul_comm (c^8)]
  exact mul_le_mul_of_nonneg_right hu (pow_nonneg (pressure_nonneg _ _ _) _)

theorem degree_sixteen {z a : ℝ} (ha : 0 ≤ a) (hc : z^8 ≤ a * (↑(Nat.factorial 16):ℝ)) : z^8 ≤ a * 47^8 := by
  apply hc.trans
  apply mul_le_mul_of_nonneg_left _ ha
  rw [show (Nat.factorial 16) = 20922789888000 by decide]
  norm_num

variable [Nonempty I]

theorem rank_lower (ha : ∀ i, 0 < levels A i) (b : ℝ) (q : ℕ) :
    reference A 2 q b ≤ rankValue (resolvent A b) q * pressure A 2 0 := by
  apply point_lower _ ha _ _ (rankValue_nn _ _)
  rw [rankValue_power,inverse_product _ ha]
  exact (product_bounds _ (slots_nn A b) q).1

theorem rank_upper (ha : ∀ i, 0 < levels A i) (b : ℝ) :
    rankValue (resolvent A b) 16 * pressure A 2 0 ≤ 47 * reference A 2 16 b := by
  apply point_upper _ ha _ _ (by norm_num)
  apply degree_sixteen (through_nn _ (slots_nn A b) 16)
  rw [rankValue_power,inverse_product _ ha]
  exact (product_bounds _ (slots_nn A b) 16).2

#print axioms XuGap.WardDeflated.point_lower
#print axioms XuGap.WardDeflated.point_upper
#print axioms XuGap.WardDeflated.degree_sixteen
#print axioms XuGap.WardDeflated.rank_lower
#print axioms XuGap.WardDeflated.rank_upper

end XuGap.WardDeflated
