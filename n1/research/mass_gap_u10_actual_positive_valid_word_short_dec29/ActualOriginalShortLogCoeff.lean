import Mathlib.Data.Complex.Norm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace XuGap
/-- Actual principal log series nonlinear slot k=n+2 has explicit
alternating coefficient, absolute value ≤1/2. -/
theorem actualShortLogCoeff (n:Nat):‖(-1:ℂ)^(n+3)/((n+2:Nat):ℂ)‖≤1/2:=by
  have h1:‖(1:ℂ)‖=1:=by simpa only [Nat.cast_one] using Complex.norm_natCast 1
  rw [Complex.norm_div,Complex.norm_pow,norm_neg,h1,one_pow,Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity)).mpr
  have hn:0≤(n:ℝ):=Nat.cast_nonneg n
  push_cast
  linarith
#print axioms actualShortLogCoeff
end XuGap
