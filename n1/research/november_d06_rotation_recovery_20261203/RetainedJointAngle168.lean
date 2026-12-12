import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Finite scalar checks for the retained-block angle proof. -/
namespace D06RetainedJointAngle168

theorem strict_variance_transfer (ret total k : ℚ)
    (h : ret ≤ k * (total - ret)) :
    (1+k)*ret ≤ k*total := by linarith

theorem block_projection_form (v p q r : ℚ)
    (h : p + q ≤ (1+r)*v) :
    (1-r)*v ≤ (v-p)+(v-q) := by linarith

theorem gaussian_sum_forms (r x y : ℚ) :
    (1-r*r)*(x*x+y*y)-(1-r)*(x*x+y*y+2*r*x*y)
       = r*(1-r)*(x-y)^2 := by ring

theorem gated_lift (s jet avg : ℚ) (h : s ≤ jet) (h' : jet ≤ avg)
    (good : Bool) : s ≤ (if good then jet else s) ∧
                     (if good then jet else s) ≤ avg := by
  cases good <;> simp [h, h', le_trans h h']

#print axioms strict_variance_transfer
#print axioms block_projection_form
#print axioms gaussian_sum_forms
#print axioms gated_lift

end D06RetainedJointAngle168
