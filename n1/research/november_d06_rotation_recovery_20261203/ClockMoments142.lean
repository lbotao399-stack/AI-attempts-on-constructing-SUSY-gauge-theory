import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace D06ClockMoments142
open scoped BigOperators

/-- Squared endpoints control a signed rare pair; no operator Loewner order. -/
theorem abs_pair (x y : ℝ) : 2 * |x*y| ≤ x^2+y^2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]

/-- A true submeasure is dominated in each nonnegative summand. -/
theorem dominated_tail {ι : Type*} (I : Finset ι) (p q g : ι → ℝ)
    (hqp : ∀ i ∈ I, q i ≤ p i) :
    (∑ i ∈ I, q i * (g i)^2) ≤ ∑ i ∈ I, p i * (g i)^2 := by
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (hqp i hi) (sq_nonneg _)

/-- Two-part truncation: any rare weights q (including dependent on g) cost
the low threshold times their mass, plus a true full-measure tail bound. -/
theorem rare_tail {ι : Type*} [DecidableEq ι] (I : Finset ι) (p q g : ι → ℝ)
    (L : ℝ) (hq : ∀ i ∈ I, 0 ≤ q i) (hqp : ∀ i ∈ I, q i ≤ p i) :
    (∑ i ∈ I, q i * (g i)^2) ≤
      L^2*(∑ i ∈ I, q i) + ∑ i ∈ I.filter (fun i => L^2 < (g i)^2), p i * (g i)^2 := by
  classical
  rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hh : L^2 < (g i)^2
  · simp only [hh, ite_true]
    have h1 := mul_le_mul_of_nonneg_right (hqp i hi) (sq_nonneg (g i))
    have h2 : 0 ≤ L^2 * q i := mul_nonneg (sq_nonneg _) (hq i hi)
    linarith
  · simp only [hh, ite_false, add_zero]
    have hh' : (g i)^2 ≤ L^2 := le_of_not_gt hh
    calc
      q i * (g i)^2 ≤ q i * L^2 := mul_le_mul_of_nonneg_left hh' (hq i hi)
      _ = L^2 * q i := by ring

theorem conditioning_loss (r b : ℝ) (hr : r < 1) :
    1 - (1-b)/(1-r) = (b-r)/(1-r) := by
  have hn : 1-r ≠ 0 := by linarith
  field_simp
  ring

/-- With the unit-spatial-profile price, β=4 log N, V=N^4,
the worst fixed-P physical boundary transfer at clock N^2 is N^-16. -/
theorem fixed_calendar (N : ℝ) (hN : 0 < N) :
    N^2*N^4*N^2/N^24 = 1/N^16 := by field_simp

theorem joint_calendar (N : ℝ) (hN : 0 < N) :
    N*N^4*N^2/N^24 = 1/N^17 := by field_simp

/-- Localized quartic multiplier has no worse spatial price. -/
theorem quartic_multiplier (a r : ℝ) (ha : 0 < a) (hr : 0 ≤ r)
    (har : a*r ≤ 1) : a^2*r^4 ≤ 1/a^2 := by
  have hx : 0 ≤ a*r := mul_nonneg ha.le hr
  have hx2 : (a*r)^2 ≤ 1 := by nlinarith
  have hx4 : (a*r)^4 ≤ 1 := by
    calc
      (a*r)^4 = ((a*r)^2)^2 := by ring
      _ ≤ 1^2 := pow_le_pow_left₀ (sq_nonneg _) hx2 2
      _ = 1 := by ring
  apply (le_div_iff₀ (show 0 < a^2 by positivity)).2
  calc
    a^2*r^4*a^2 = (a*r)^4 := by ring
    _ ≤ 1 := hx4

/-- Resolvent normalized powers include all zero modes. -/
theorem zero_filter (l : ℝ) (hl : 0 < l) (j : ℕ) :
    (l/(l+0))^j = 1 := by simp [div_self (ne_of_gt hl)]

#print axioms abs_pair
#print axioms dominated_tail
#print axioms rare_tail
#print axioms conditioning_loss
#print axioms fixed_calendar
#print axioms joint_calendar
#print axioms quartic_multiplier
#print axioms zero_filter
end D06ClockMoments142
