import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Finite quadratic bookkeeping only; not a proof of the analytic Hessian law. -/
namespace D06RetainedGaugeSchur165

theorem completed_minimum (d z c b : ℚ) (h : d*z + c = 0) :
    b + 2*c*z + d*z^2 = b+c*z := by
  have k := congrArg (fun x : ℚ => z*x) h
  nlinarith

theorem two_star_recenter (x y z : ℚ) :
    (z-x)^2 + (z-y)^2 = 2*(z-(x+y)/2)^2 + (x-y)^2/2 := by
  ring

#print axioms completed_minimum
#print axioms two_star_recenter

end D06RetainedGaugeSchur165
