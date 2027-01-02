import BareBound.Ordered

/-! The physical mass enters as a convex sum or a signed difference of contractions. The bound is one on the entire interval from minus one to one. -/
namespace XuGap.BareBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} (H : Op n)

theorem affine (A : Op n) (m : ℝ) :
    (m:ℂ) • (1:Op n) + ((1-m:ℝ):ℂ) • ((1/2:ℂ) • (1+A)) =
      (((1+m)/2:ℝ):ℂ) • (1:Op n) + (((1-m)/2:ℝ):ℂ) • A := by
  push_cast
  module

theorem half_abs (m : ℝ) : |(1+m)/2| + |(1-m)/2| = max 1 |m| := by
  rcases le_total m 0 with h|h
  · rw [abs_of_nonpos h,max_def]
    split <;> simp only [abs_of_nonneg (show 0 ≤ (1-m)/2 by linarith)]
    · rw [abs_of_nonpos (by linarith : (1+m)/2 ≤ 0)]
      ring
    rw [abs_of_nonneg (by linarith : 0 ≤ (1+m)/2)]
    ring
  rw [abs_of_nonneg h,max_def]
  split <;> simp only [abs_of_nonneg (show 0 ≤ (1+m)/2 by linarith)]
  · rw [abs_of_nonpos (by linarith : (1-m)/2 ≤ 0)]
    ring
  rw [abs_of_nonneg (by linarith : 0 ≤ (1-m)/2)]
  ring

theorem sharp [NeZero n] {A : Op n} (m : ℝ) (h : ‖A‖ ≤ 1) :
    ‖(m:ℂ) • (1:Op n) + ((1-m:ℝ):ℂ) • ((1/2:ℂ) • (1+A))‖ ≤ max 1 |m| := by
  rw [affine,← half_abs]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_one,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) h)

end
end XuGap.BareBound
#print axioms XuGap.BareBound.affine
#print axioms XuGap.BareBound.half_abs
#print axioms XuGap.BareBound.sharp
