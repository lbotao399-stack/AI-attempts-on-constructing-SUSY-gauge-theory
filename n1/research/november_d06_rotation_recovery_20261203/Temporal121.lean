import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Finite arithmetic and combinatorics of the genuine high-high temporal
jet. The signed source and the analytic transfer suppliers are not axioms. -/
namespace Temporal121
open scoped BigOperators

theorem degree_move (a b y : ℕ) (hy : y ≤ b) : (a + (b-y)) + y = a+b := by omega

theorem later_spend {α : Type*} (s : Finset α) (y d : α → ℝ) (h : ℝ)
    (hy : ∀ e ∈ s, y e ≤ h) (hd : ∀ e ∈ s, 0 ≤ d e) :
    ∑ e ∈ s, y e * d e ≤ h * ∑ e ∈ s, d e := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun e he => mul_le_mul_of_nonneg_right (hy e he) (hd e he))

theorem binom_tilt (n h : ℕ) (z : ℝ) (hz : 0 < z) (hh : h ≤ n) :
    (n.choose h : ℝ) * z^h ≤ (z+1)^n := by
  rw [add_pow]
  have hp : ∀ j ∈ Finset.range (n+1), 0 ≤ z^j * 1^(n-j) * (n.choose j : ℝ) := by
    intro j _; positivity
  have hi := Finset.single_le_sum hp (show h ∈ Finset.range (n+1) by simp; omega)
  simpa [mul_comm] using hi

theorem limit_root (x : ℝ) (hx : 0 < x) (he : (4-5*x)^2=11) (hb : x < 1/5) :
    x < 13668/100000 := by
  by_contra! hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ (4-5*x)+(4-5*(13668/100000:ℝ)) by linarith)]

theorem length_slack : (13668/100000:ℚ)*(1+1/20000) < 13669/100000 := by norm_num

theorem chord_price (t : ℝ) : 4*(1-t^2) ≤ 8*(1-t) := by nlinarith [sq_nonneg (1-t)]

theorem gain_factor (z rho : ℝ) (hz : 0 < z) (hr : 0 ≤ rho)
    (hc : rho ≤ z^2/64) : 4*Real.sqrt rho ≤ z/2 := by
  nlinarith [Real.sq_sqrt hr, Real.sqrt_nonneg rho, sq_nonneg (Real.sqrt rho - z/8)]

theorem shell_bill (ell depth : ℝ) (hl : 0 ≤ ell) (hh : depth ≤ ell/7000) :
    10*depth + ell/1000 ≤ ell/400 := by linarith

theorem power_conversion (delta gain : ℝ) : 8*(12*delta+gain) = 96*delta+8*gain := by ring

#print axioms degree_move
#print axioms later_spend
#print axioms binom_tilt
#print axioms limit_root
#print axioms length_slack
#print axioms chord_price
#print axioms gain_factor
#print axioms shell_bill
#print axioms power_conversion
end Temporal121
