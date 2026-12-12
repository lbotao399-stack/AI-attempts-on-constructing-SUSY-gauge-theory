import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace D06TwoColorSchur166

theorem two_step_recenter (z h x y : ℚ) :
    (h + z*y-x) + z*(h + z*x-y) =
      (1+z)*(h+(z-1)*x) := by ring

theorem equal_size_means (a b da db : ℚ) (h : a+b=0) :
    (a+da)+(b+db)=da+db := by linarith

theorem absorb_small_momentum (x w r c : ℚ)
    (h : r*x ≤ c*(w+r^2*x)) (hr : 0 ≤ r*x)
    (hc : c*r ≤ 1/2) : r*x ≤ 2*c*w := by
  have hprod := mul_le_mul_of_nonneg_right hc hr
  nlinarith

theorem four_dimensional_diffusive_count (r η : ℚ) (h : r^2 = η) :
    r^4 = η^2 := by nlinarith [congrArg (fun x : ℚ => x*x) h]

#print axioms two_step_recenter
#print axioms equal_size_means
#print axioms absorb_small_momentum
#print axioms four_dimensional_diffusive_count

end D06TwoColorSchur166
