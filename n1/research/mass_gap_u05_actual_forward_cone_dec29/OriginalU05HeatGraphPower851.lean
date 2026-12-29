import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace XuGap.NativeSchwartz
theorem originalU05HeatGraphPower851 (E s : ℝ) (hE : 0 ≤ E) (hs : 0 < s)
    (k : ℕ) : E^k * Real.exp (-(s*E)) ≤ (k.factorial:ℝ)/s^k := by
  have h := Real.pow_div_factorial_le_exp (s*E) (mul_nonneg hs.le hE) k
  have hfact : (0:ℝ) < k.factorial := by positivity
  have hp : 0 < s^k := pow_pos hs _
  have hbound := (div_le_iff₀ hfact).mp h
  rw [mul_pow] at hbound
  rw [Real.exp_neg,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hp).mpr
  simpa only [mul_comm] using hbound

#print axioms originalU05HeatGraphPower851
end XuGap.NativeSchwartz
