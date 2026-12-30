import XuGap.WardImbalanceCancel

/-!
# Convert one-sided residual estimates into a product bound
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardImbalance

theorem exp_triple (a b : ℝ) : Real.exp a ^ 3 * Real.exp b = Real.exp (3*a+b) := by
  rw [pow_succ,pow_two,← Real.exp_add,← Real.exp_add,← Real.exp_add,
    show a+a+a+b = 3*a+b by ring]

theorem exp_small {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) : Real.exp x ≤ 1+2*x := by
  have h := Real.exp_bound_div_one_sub_of_interval hx (by linarith)
  apply le_trans h
  apply (div_le_iff₀ (show 0 < 1-x by linarith)).mpr
  linarith only [mul_le_mul_of_nonneg_left hx' hx]

theorem real_pair_bound {t A B u E x y : ℝ} (ht : balanced t)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : x ≤ Real.exp (u * quadratic A B t + E))
    (h₂ : y ≤ Real.exp (u * quadratic A B (-2*t) + E)) :
    x^3*y ≤ Real.exp (4*u*(A+B)+4*E) := by
  apply le_trans (mul_le_mul (pow_le_pow_left₀ hx h₁ 3) h₂ hy (by positivity))
  rw [exp_triple]
  apply le_of_eq
  congr 1
  linarith only [congrArg (fun a => u*a) (balance_both ht A B)]

#print axioms XuGap.WardImbalance.exp_triple
#print axioms XuGap.WardImbalance.exp_small
#print axioms XuGap.WardImbalance.real_pair_bound

end XuGap.WardImbalance
