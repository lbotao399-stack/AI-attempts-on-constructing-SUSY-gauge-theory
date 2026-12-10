import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open scoped BigOperators
namespace D06SoftStripQuotient131

-- Weighted conditional mean squared error, exact for two event fibers.
theorem conditional_pythagoras (g x y : ℝ) :
    g*x^2+(1-g)*y^2-(g*x+(1-g)*y)^2 = g*(1-g)*(x-y)^2 := by ring

-- Actual norm comparison for two source residuals in any normed additive group.
-- This is not a scalar positivity claim about a quotient transition.
theorem two_stage_residual_bound {E : Type*} [NormedAddCommGroup E]
    (r t p q : E) (h : t-r=p+q) :
    |‖t‖-‖r‖| ≤ ‖p‖+‖q‖ := by
  calc
    |‖t‖-‖r‖| ≤ ‖t-r‖ := abs_norm_sub_norm_le t r
    _ = ‖p+q‖ := by rw [h]
    _ ≤ ‖p‖+‖q‖ := norm_add_le _ _

-- Integrate only true local squared error budgets; do not sum conditional
-- kernel TV or multiply an error for each independent raw coordinate.
theorem summed_errors {ι : Type*} [Fintype ι]
    (e0 e1 a b : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (he0 : ∀ i, 0 ≤ e0 i) (he1 : ∀ i, 0 ≤ e1 i)
    (ha : ∀ i, |a i-b i| ≤ c*(e0 i+e1 i)) :
    ∑ i, (a i-b i)^2 ≤ 2*c^2*(∑ i, e0 i^2 + ∑ i, e1 i^2) := by
  have h1 : ∀ i, (a i-b i)^2 ≤ 2*c^2*(e0 i^2+e1 i^2) := by
    intro i
    have hpos : 0 ≤ c*(e0 i+e1 i) := mul_nonneg hc (add_nonneg (he0 i) (he1 i))
    have hsq : (a i-b i)^2 ≤ (c*(e0 i+e1 i))^2 := by
      have h:=mul_nonneg (sub_nonneg.mpr (ha i)) (add_nonneg hpos (abs_nonneg (a i-b i)))
      nlinarith [sq_abs (a i-b i)]
    have hdiff : 0 ≤ c^2*(e0 i-e1 i)^2 := by positivity
    nlinarith [show (c*(e0 i+e1 i))^2 = c^2*(e0 i+e1 i)^2 by ring,
      show c^2*(e0 i-e1 i)^2 =
        2*c^2*(e0 i^2+e1 i^2)-c^2*(e0 i+e1 i)^2 by ring]
  calc
    ∑ i, (a i-b i)^2 ≤ ∑ i, 2*c^2*(e0 i^2+e1 i^2) := Finset.sum_le_sum (fun i _ => h1 i)
    _ = 2*c^2*(∑ i, e0 i^2 + ∑ i, e1 i^2) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]

-- The actual local defect exponent is one power stronger than the global
-- gate; after a W^-3 cumulative price at W≥c/N the margin remains positive.
theorem local_exponent :
    4*(109845/64000:ℚ)-3 = 61845/16000 ∧
    4*(109845/64000:ℚ)-4 = 45845/16000 ∧
    61845/16000-(3:ℚ)=13845/16000 ∧
    61845/16000-(2:ℚ)>1 := by norm_num

#print axioms conditional_pythagoras
#print axioms two_stage_residual_bound
#print axioms summed_errors
#print axioms local_exponent
end D06SoftStripQuotient131
