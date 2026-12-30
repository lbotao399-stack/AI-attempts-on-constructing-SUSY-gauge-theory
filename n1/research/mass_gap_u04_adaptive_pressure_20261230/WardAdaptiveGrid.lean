import XuGap.WardAdaptiveRescale

/-!
# A dyadic grid in the fourth power of the spectral threshold
-/

noncomputable section
namespace XuGap.WardAdaptive

def radius (b : ℝ) (j : ℕ) := b * (Real.sqrt (Real.sqrt (1/2)))^j

theorem radius_zero (b : ℝ) : radius b 0 = b := by simp [radius]

theorem radius_pos {b : ℝ} (hb : 0 < b) (j : ℕ) : 0 < radius b j := by
  unfold radius
  positivity

theorem radius_antitone {b : ℝ} (hb : 0 ≤ b) : Antitone (radius b) := by
  have hh : Real.sqrt (Real.sqrt (1/2)) ≤ 1 := by
    rw [Real.sqrt_le_iff, Real.sqrt_le_iff]
    norm_num
  exact fun i j hij => mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (Real.sqrt_nonneg _) hh hij) hb

theorem radius_le {b : ℝ} (hb : 0 ≤ b) (j : ℕ) : radius b j ≤ b := by
  simpa only [radius_zero] using radius_antitone hb (Nat.zero_le j)

theorem radius_formula (b : ℝ) (j : ℕ) : b^4 = 2^j * radius b j ^ 4 := by
  have he : (Real.sqrt (Real.sqrt (1/2)))^4 = 1/2 := by
    rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  rw [radius,mul_pow,pow_right_comm (Real.sqrt _),he,mul_left_comm,← mul_pow]
  norm_num

theorem radius_next (b : ℝ) (j : ℕ) : radius b j ^ 4 = 2 * radius b (j+1) ^ 4 := by
  apply mul_left_cancel₀ (show (2:ℝ)^j ≠ 0 by positivity)
  rw [← radius_formula,← mul_assoc,← pow_succ,← radius_formula]

theorem weight (j : ℕ) : ((4:ℝ)^j)^8 = (2^j)^16 := by
  rw [pow_right_comm,pow_right_comm (2:ℝ)]
  norm_num

#print axioms XuGap.WardAdaptive.radius
#print axioms XuGap.WardAdaptive.radius_zero
#print axioms XuGap.WardAdaptive.radius_pos
#print axioms XuGap.WardAdaptive.radius_antitone
#print axioms XuGap.WardAdaptive.radius_le
#print axioms XuGap.WardAdaptive.radius_formula
#print axioms XuGap.WardAdaptive.radius_next
#print axioms XuGap.WardAdaptive.weight

end XuGap.WardAdaptive
