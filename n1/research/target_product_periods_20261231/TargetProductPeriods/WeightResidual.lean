import TargetProductPeriods.Compensation

/-! Convert between absolute compensated errors and relative errors without interchanging the limits. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {x y : ℕ → ℂ} {z D : ℂ}

theorem residual_near (ht : Tendsto y atTop (𝓝 D)) {ε : ℝ} (he : 0 < ε) (hd : D ≠ 0)
    (z : ℂ) : ∀ᶠ n in atTop, ‖z * y n - z * D‖ < ε * ‖D‖ := by
  have hb := Metric.tendsto_nhds.mp (ht.const_mul z) _ (mul_pos he (norm_pos_iff.mpr hd))
  simpa only [dist_eq_norm] using hb

theorem error_move {x y D z : ℂ} {a b : ℝ}
    (hx : ‖x-z*D‖ < a) (hy : ‖z*y-z*D‖ < b) : ‖x-z*y‖ < a+b := by
  rw [← dist_eq_norm] at hx hy ⊢
  exact (dist_triangle_right x (z*y) (z*D)).trans_lt (add_lt_add hx hy)

theorem weighted_error (ht : Tendsto y atTop (𝓝 D)) (hd : D ≠ 0)
    {ε : ℝ} (he : 0 < ε)
    (h : ∀ᶠ n in atTop, ‖x n - z * D‖ < ε / 4 * ‖D‖) :
    ∀ᶠ n in atTop, ‖x n - z * y n‖ < ε * ‖y n‖ := by
  filter_upwards [h,residual_near ht (by positivity : 0 < ε/4) hd z,
    norm_sandwich hd ht] with n hn h' hh
  exact (error_move hn h').trans_le (by linarith [mul_le_mul_of_nonneg_left hh.1.le he.le])

theorem unweighted_error (ht : Tendsto y atTop (𝓝 D)) (hd : D ≠ 0)
    {ε : ℝ} (he : 0 < ε)
    (h : ∀ᶠ n in atTop, ‖x n - z * y n‖ < ε / 4 * ‖y n‖) :
    ∀ᶠ n in atTop, ‖x n - z * D‖ < ε * ‖D‖ := by
  filter_upwards [h,residual_near ht (half_pos he) hd z,
    norm_sandwich hd ht] with n hn h' hh
  rw [norm_sub_rev] at h'
  exact (error_move hn h').trans_le (by linarith [mul_le_mul_of_nonneg_left hh.2.le he.le])

end
end TargetReconstruction.UniformOrder
