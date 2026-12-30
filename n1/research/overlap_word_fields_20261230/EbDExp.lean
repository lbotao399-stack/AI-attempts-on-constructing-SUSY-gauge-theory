import ChVHeat

/-! Quadratic control of the positive heat difference, uniform in energy. -/
noncomputable section
namespace WordShift

theorem remainder {x : ℝ} (h : 0 ≤ x) :
    0 ≤ Real.exp (-x) - 1 + x ∧ Real.exp (-x) - 1 + x ≤ x ^ 2 := by
  constructor
  · linarith [Real.add_one_le_exp (-x)]
  · have a : Real.exp (-x) ≤ 1 / (x+1) := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp x)
    have b : 1 / (x+1) ≤ x^2 + 1 - x := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [show 0 ≤ x^3 from by positivity]
    linarith

theorem residual {h x : ℝ} (t : 0 < h) (p : 0 ≤ x) :
    |((Real.exp (-h*x) - 1 + h*x) / (h * (1+x)^2))| ≤ h := by
  have l := remainder (mul_nonneg t.le p)
  rw [neg_mul,abs_of_nonneg (div_nonneg l.1 (by positivity))]
  apply (div_le_iff₀ (by positivity)).mpr
  refine l.2.trans ?_
  nlinarith [show 0 ≤ h^2 * (1+2*x) from by positivity]

#print axioms WordShift.remainder
#print axioms WordShift.residual
end WordShift
