import XuGap.ActualCoordinateProjection
import XuGap.ActualTestShift

set_option maxHeartbeats 1000000

noncomputable section

open Set Metric Filter Topology

open scoped SchwartzMap

namespace XuGap

theorem actual_small_smul_radius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {r : ℝ} (hr : 0<r) :
    ∃ δ : ℝ, 0<δ ∧ ∀ t : ℝ, -δ<t → t<δ → ‖t • x‖≤r := by
  let δ := r/(1+‖x‖)
  refine ⟨δ,by dsimp [δ]; positivity,fun t ht1 ht2 => ?_⟩
  rw [norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ δ*‖x‖ := mul_le_mul_of_nonneg_right (abs_lt.2 ⟨ht1,ht2⟩).le (norm_nonneg _)
    _ ≤ r := by
      dsimp [δ]
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hr.le

end XuGap
