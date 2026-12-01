import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace NovemberEffectiveSupportedPower

theorem telescope_step {R : Type*} [Ring R] (a b : R) (n : ℕ) :
    a^(n+1)-b^(n+1) = (a^n-b^n)*a + b^n*(a-b) := by
  rw [pow_succ, pow_succ, sub_mul, mul_sub]
  abel

theorem power_expense (near tail factor : ℝ)
    (hn : near ≤ 1/8) (ht : tail ≤ 1/8) (hn0 : 0 ≤ near)
    (hf : factor ≤ 2) :
    factor*near+tail ≤ 1/2 := by
  have h := mul_le_mul_of_nonneg_right hf hn0
  linarith

theorem tail_weight (c l p d : ℝ) (hl : 0 ≤ l) (hd : p ≤ d) :
    Real.exp (c+l*d) * Real.exp (-(l*p)) ≥ Real.exp c := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hl (sub_nonneg.mpr hd)]

theorem reserve_power {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    x^n ≤ y^n := pow_le_pow_left₀ hx hxy n

theorem margin_split (q R e tail : ℝ)
    (h : tail ≤ (1-q)/8) (he : R*e ≤ (1-q)/8) (hq : q ≤ 1) :
    q+tail+R*e ≤ (1+q)/2 := by linarith

theorem diameter_join {a b c d : ℝ} (h : a ≤ b+c) (hb : b ≤ d) :
    a ≤ d+c := by linarith

theorem inverse_leg_algebra {R : Type*} [Ring R] (c q s t : R) :
    c - c*q*s*t*c = c - (c*q)*s*(t*c) := by simp only [mul_assoc]

#print axioms telescope_step
#print axioms power_expense
#print axioms tail_weight
#print axioms reserve_power
#print axioms margin_split
#print axioms diameter_join
#print axioms inverse_leg_algebra

end NovemberEffectiveSupportedPower
