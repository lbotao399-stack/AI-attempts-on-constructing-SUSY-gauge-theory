import TargetCellBounds.BoardLaw

/-! Derive the reflected square bound from positivity on combinations of two halves. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

theorem two_by_two {x y : ℝ} {z : ℂ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ u v : ℂ, 0 ≤ ‖u‖^2 * x + ‖v‖^2 * y + 2 * (star u * v * z).re) :
    ‖z‖^2 ≤ x*y := by
  have he (t : ℝ) : 0 ≤ ‖z‖^2 * x + t^2 * y - 2 * t * ‖z‖^2 := by
    have h' := h (-z) t
    rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs,star_neg,
      neg_mul,neg_mul,mul_right_comm (star z),Complex.star_def,Complex.conj_mul',
      ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.neg_re,Complex.ofReal_re] at h'
    linarith
  by_cases hz : z = 0
  · simp [hz,mul_nonneg hx hy]
  have hp : 0 < ‖z‖^2 := by positivity
  have ht := he x
  rcases hx.eq_or_lt with h₀ | h₀
  · subst x
    have := he (‖z‖^2 / (y+1))
    field_simp at this
    nlinarith [mul_nonneg hy (sq_nonneg (‖z‖^2))]
  exact le_of_mul_le_mul_left (by nlinarith) h₀

end
end TargetReconstruction.Cells
