import XuGap.WardAdaptiveGrid

/-!
# Uniform comparison with degree sixteen at the first crossing
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

theorem determinant_power (t : ℝ) :
    pressure A 2 t ^ 8 = ∑ u, monomial A 2 t u := by
  rw [all_terms,smooth_volume]
  exact pressure_pow A (show 0 < 2 by decide) t

theorem at_zero {b : ℝ} (hb : 0 < b) (hc : count A 2 b ≤ 16) :
    pressure A 2 b ≤ 13 * reference A 2 16 b := by
  apply le_of_pow_le_pow_left₀ (show 8 ≠ 0 by decide) (mul_nonneg (by norm_num) (reference_nn _ _ _ _))
  rw [determinant_power,mul_pow]
  have hr : reference A 2 16 b ^ 8 = retained A 2 16 b := reference_pow _ _ _ _ (by decide)
  rw [hr]
  have h : count A 2 b ≤ (↑(16:ℕ):ℝ) := by simpa
  exact (below A 2 hb h).trans (mul_le_mul_of_nonneg_right (by norm_num) (retained_nn _ _ _ _))

theorem crossing {b : ℝ} (hb : 0 < b) (j : ℕ)
    (hc : count A 2 (radius b j) ≤ 16) (hl : j=0 ∨ 16 ≤ count A 2 (radius b (j-1))) :
    reference A 2 16 b ≤ 4^j * pressure A 2 (radius b j) ∧
    4^j * pressure A 2 (radius b j) ≤ 13 * reference A 2 16 b := by
  have hr : reference A 2 16 b ^ 8 = retained A 2 16 b := reference_pow _ _ _ _ (by decide)
  constructor
  · apply le_of_pow_le_pow_left₀ (show 8 ≠ 0 by decide)
      (mul_nonneg (by positivity) (pressure_nonneg _ _ _))
    rw [hr,mul_pow,weight,determinant_power]
    exact scaled_upper A 2 (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (radius_formula b j) _
  cases j with
  | zero =>
    rw [radius_zero] at hc
    simpa only [radius_zero,pow_zero,one_mul] using at_zero A hb hc
  | succ i =>
    have hh : (↑(16:ℕ):ℝ) ≤ count A 2 (radius b i) := by simpa using hl
    have ht : count A 2 (radius b (i+1)) ≤ (↑(16:ℕ):ℝ) := by simpa
    apply le_of_pow_le_pow_left₀ (show 8 ≠ 0 by decide)
      (mul_nonneg (by norm_num) (reference_nn _ _ _ _))
    rw [mul_pow,mul_pow,hr,weight,determinant_power]
    refine (scaled_lower A 2 (radius_pos hb i) (radius_pos hb (i+1)) (by norm_num : (0:ℝ) ≤ 2)
      (by positivity) (radius_formula b (i+1)) (radius_next b i) hh ht).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) (retained_nn _ _ _ _)

#print axioms XuGap.WardAdaptive.determinant_power
#print axioms XuGap.WardAdaptive.at_zero
#print axioms XuGap.WardAdaptive.crossing

end XuGap.WardAdaptive
