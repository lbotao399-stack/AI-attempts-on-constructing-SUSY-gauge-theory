import Regularity.Contraction

/-!
# Polynomial moment gain without dividing by the zero Fourier frequency
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory


open XuGap.NativePTransitions947 (Shift)

theorem gain {a b : ℝ} (ha : 0 ≤ a) {k : Shift} (r : ℕ)
    (h : square k * a ≤ height k * b) :
    a * height k ^ (r+1) ≤ 2 * (a * height k ^ r + b * height k ^ r) := by
  have u := height_pos k
  have v : 1 ≤ height k := le_add_of_nonneg_right (norm_nonneg _)
  have z := mul_le_mul_of_nonneg_right (weight_sq k) ha
  have g : a * height k ≤ 2 * (a+b) := by
    apply le_of_mul_le_mul_left _ u
    nlinarith only [h,z,le_mul_of_one_le_left ha v]
  rw [pow_succ,mul_comm (height k ^ r),←mul_assoc]
  nlinarith only [mul_le_mul_of_nonneg_right g (pow_nonneg u.le r)]

#print axioms XuGap.MagneticGrid.Regularity.gain

end XuGap.MagneticGrid.Regularity
