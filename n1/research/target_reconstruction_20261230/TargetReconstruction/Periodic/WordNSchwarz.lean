import TargetReconstruction.Periodic.Nodes

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace WordN


/-- The Cauchy-Schwarz inequality from positivity of a `2 × 2` matrix. -/
theorem schwarz {x u v y : ℂ} (h : ∀ a b : ℂ, 0 ≤ (star a * a * x + star a * b * u + star b * a * v + star b * b * y).re ∧
      (star a * a * x + star a * b * u + star b * a * v + star b * b * y).im = 0) :
    ‖u‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
  have h1 := h 1 0
  have h2 := h 0 1
  have h3 := (h 1 1).2
  have h4 := (h 1 Complex.I).2
  simp only [star_one, star_zero, one_mul, zero_mul, mul_zero, add_zero, zero_add, mul_one,
    Complex.add_im, RCLike.star_def, Complex.conj_I, neg_mul, Complex.neg_im, Complex.I_mul_im,
    Complex.I_mul_I, neg_neg] at h1 h2 h3 h4
  have hx : ‖x‖ = x.re := by
    have : x = (x.re : ℂ) := by apply Complex.ext <;> simp [h1.2]
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by simpa using h1.1)]; simp
  have hy : ‖y‖ = y.re := by
    have : y = (y.re : ℂ) := by apply Complex.ext <;> simp [h2.2]
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by simpa using h2.1)]; simp
  have hvr : v.re = u.re := by rw [h1.2] at h4; linarith [h2.2]
  have hvi : v.im = -u.im := by linarith [h1.2, h2.2]
  have hn : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have q : ∀ t s : ℝ, 0 ≤ t ^ 2 * x.re - 2 * t * s * ‖u‖ ^ 2 + s ^ 2 * ‖u‖ ^ 2 * y.re := by
    intro t s
    have := (h t (-(s : ℂ) * star u)).1
    simp only [RCLike.star_def, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_conj,
      Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, hvr, hvi, h1.2, h2.2] at this
    rw [hn]
    nlinarith [this]
  rw [hx, hy]
  have g0 : 0 ≤ ‖u‖ ^ 2 := by positivity
  generalize ‖u‖ ^ 2 = g at *
  rcases (h1.1).lt_or_eq with hx0 | hx0
  · by_contra hc
    push Not at hc
    have := q g x.re
    have hg : 0 < g := lt_of_le_of_lt (mul_nonneg h1.1 h2.1) hc
    nlinarith [mul_pos hx0 hg]
  · rcases (h2.1).lt_or_eq with hy0 | hy0
    · have := q y.re 1
      nlinarith
    · have := q 1 1
      rw [← hx0, ← hy0] at this ⊢
      nlinarith

end WordN
end
end TargetReconstruction.Periodic
