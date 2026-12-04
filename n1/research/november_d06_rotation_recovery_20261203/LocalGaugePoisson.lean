import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace LocalGaugePoisson
theorem lyapunov_square (v g : ℝ) : 2*v*g-v^2 ≤ g^2 := by nlinarith [sq_nonneg (g-v)]
theorem cap_gap (r : ℝ) (hr : 12 ≤ r) : 0 < r-21/2 := by linarith
theorem middle_gradient : (3 : ℚ)*(1/2-(1/2)^3/6)-1/5>1 := by norm_num
theorem assigned_hessian : (48:ℚ)/192=1/4 := by norm_num
theorem thermal_margin (t : ℝ) (ht : 0 ≤ t) : 0 < 6+5/2*t := by linarith
theorem complete_contact (F b T O d : ℝ) (h : (F-b+T)*O=d) : (F-b)*O=d-T*O := by linarith
theorem derivative_decomp (F b T c : ℝ) (h : F=b-T+c) : -F= -b+T-c := by linarith
#print axioms lyapunov_square
#print axioms cap_gap
#print axioms middle_gradient
#print axioms assigned_hessian
#print axioms thermal_margin
#print axioms complete_contact
#print axioms derivative_decomp
end LocalGaugePoisson
