import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace D06PfStar151

-- A spin-one copy has torus weights -1,0,1. A nonzero exterior monomial
-- uses each basis vector at most once, hence two such copies reach only ±2.
theorem wedgeWindow (p q r s : ℤ) (hp : 0 ≤ p ∧ p ≤ 1)
    (hq : 0 ≤ q ∧ q ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) :
    -2 ≤ p+r-q-s ∧ p+r-q-s ≤ 2 := by constructor <;> omega

theorem colorChannels : (1:ℕ)^2 + 3^2 + 5^2 = 35 := by norm_num
theorem markedDegree (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) : i+j ≤ 8 := by omega

theorem distinctTemporalDegree (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 2) : i+j ≤ 6 := by omega

-- Comparing two UNNORMALIZED complete readers needs both variations.
theorem ratioDiff (p q n m : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
    n/p - m/q = ((n-m)*q + m*(q-p))/(p*q) := by
  field_simp
  ring

-- A conditional mass of at least floor on every bad fiber implies a small
-- exceptional exterior; expressed after disintegration, not uniform positivity.
theorem rareFiber (floor prob bad : ℝ) (hf : 0 < floor)
    (h : prob * floor ≤ bad) : prob ≤ bad/floor := (le_div_iff₀ hf).mpr h

theorem entropyBudget (c a b x : ℝ)
    (hab : a+b ≤ c/2) : -c*x^2+a*x^2+b*x^2 ≤ -(c/2)*x^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg x)]

#print axioms wedgeWindow
#print axioms colorChannels
#print axioms markedDegree
#print axioms distinctTemporalDegree
#print axioms ratioDiff
#print axioms rareFiber
#print axioms entropyBudget
end D06PfStar151
