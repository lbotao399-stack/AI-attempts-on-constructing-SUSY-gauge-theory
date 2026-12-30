import XuGap.WardImbalanceExcess

/-!
# A cancellation lower bound for two opposite exponential moments
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardImbalance

theorem exp_cycle (x t : ℝ) :
    Real.exp (t*x/2)^2 * Real.exp ((-2*t)*x/2) = 1 := by
  rw [pow_two,← Real.exp_add,← Real.exp_add,show t*x/2+t*x/2 + (-2*t)*x/2 = 0 by ring,
    Real.exp_zero]

theorem cubic_tangent (x h : ℝ) (hx : 0 < x) (hh : 0 ≤ h)
    (y : ℝ) (hy : x^2*y = 1) :
    3*h ≤ h^3*y + 2*x := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hx)
  have h₁ := mul_nonneg (sq_nonneg (x-h)) (show 0 ≤ 2*x+h by positivity)
  linarith only [h₁,congrArg (fun a : ℝ => h^3*a) hy]

theorem exp_tangent (x h t : ℝ) (hh : 0 ≤ h) :
    3*h ≤ h^3 * Real.exp ((-2*t)*x/2) + 2*Real.exp (t*x/2) :=
  cubic_tangent _ _ (Real.exp_pos _) hh _ (exp_cycle x t)

#print axioms XuGap.WardImbalance.exp_cycle
#print axioms XuGap.WardImbalance.cubic_tangent
#print axioms XuGap.WardImbalance.exp_tangent

end XuGap.WardImbalance
