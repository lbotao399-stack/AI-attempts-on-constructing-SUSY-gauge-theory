import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace D06.R143WardRadialTaper
theorem shared_edge_cancel (b ap aq : ℝ) :
    b/2*((-(1:ℝ)/8-3*ap/32)+(1/8-3*aq/32)) = -(3*b/64)*(ap+aq) := by ring

theorem extended_bulk_denominator (c : ℝ) (h : -(3:ℝ)/4 ≤ c) (ht : c ≤ 1) :
    (1-c)/4 ≤ 1-c^2 := by
  nlinarith [mul_nonneg (show 0 ≤ c+3/4 by linarith) (show 0 ≤ 1-c by linarith)]

theorem taper_exception (c : ℝ) (h : c < -(1:ℝ)/2) : 3/2 < 1-c := by linarith

/-- Pointwise change of both products; the endpoint errors need not be independent. -/
theorem endpoint_swap (x x' y y' : ℝ) :
    x*y-x'*y'=(x-x')*y+x'*(y-y') := by ring

theorem beta_calendar (b : ℝ) : (3/2:ℝ)*(4*b)=6*b := by ring

/-- Power slack in the error-to-target ratio, W≥c/N at fixed or joint P. -/
theorem power_slack (s g : ℝ) (hs : s ≤ 1) (hg : g < 1) :
    (-s-3)-(-3*s-g) < 0 := by linarith

#print axioms shared_edge_cancel
#print axioms extended_bulk_denominator
#print axioms taper_exception
#print axioms endpoint_swap
#print axioms beta_calendar
#print axioms power_slack
end D06.R143WardRadialTaper
