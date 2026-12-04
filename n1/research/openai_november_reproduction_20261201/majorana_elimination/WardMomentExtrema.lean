import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace WilsonMajorana.ThermalMoments

/-- Polynomial inequality for the independent forward endpoint. -/
theorem forward_extremum (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 2 * x ^ (n + 2) - ((n : ℝ) + 2) * x ^ 2 + n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    calc
      0 ≤ x * (2 * x ^ (n + 2) - ((n : ℝ) + 2) * x ^ 2 + n) +
            (x - 1) ^ 2 * (((n : ℝ) + 2) * x + n + 1) :=
        add_nonneg (mul_nonneg hx ih) (mul_nonneg (sq_nonneg _) (by positivity))
      _ = _ := by
        simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, pow_add, pow_one]
        ring

/-- Reciprocal inequality for the maximum positive thermal slope. -/
theorem reverse_extremum (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (n : ℝ) * x ^ (n + 2) - ((n : ℝ) + 2) * x ^ n + 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    calc
      0 ≤ ((n : ℝ) * x ^ (n + 2) - ((n : ℝ) + 2) * x ^ n + 2) +
            (x - 1) ^ 2 * x ^ n * (((n : ℝ) + 1) * x + n + 2) :=
        add_nonneg ih (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hx _)) (by positivity))
      _ = _ := by
        simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, pow_add, pow_one]
        ring

#print axioms forward_extremum
#print axioms reverse_extremum

/-- Clearing the forward maximum's denominator after writing the node as u*x. -/
theorem forward_node (n : ℕ) {u x : ℝ} (hx : 0 ≤ x)
    (hu : (n : ℝ) * u ^ (n + 2) = 2) :
    ((n : ℝ) + 2) * (u*x)^2 ≤ (n : ℝ) * u^2 * (1 + (u*x)^(n+2)) := by
  rw [mul_pow u x (n+2), mul_pow u x 2]
  have h := mul_nonneg (sq_nonneg u) (forward_extremum n hx)
  nlinarith only [h, congrArg (fun y : ℝ => u^2 * x^(n+2) * y) hu]

/-- Clearing the reverse slope denominator at the stationary root r. -/
theorem reverse_node (n : ℕ) {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x)
    (hroot : ((n : ℝ) + 2)*r^2 + 2*r^(n+2) = n) :
    ((n : ℝ) + 2) * (r*x)^n * (1 - (r*x)^2)
      ≤ 2*r^n*(1 + (r*x)^(n+2)) := by
  rw [mul_pow r x (n+2), mul_pow r x n, mul_pow r x 2]
  have h := mul_nonneg (pow_nonneg hr n) (reverse_extremum n hx)
  have hr' := congrArg (fun y : ℝ => r^n*x^(n+2)*y) hroot
  simp only [pow_add] at h hr' ⊢
  nlinarith only [h, hr']

#print axioms forward_node
#print axioms reverse_node

/-- The first 2*k geometric terms pair into the earlier odd clock shifts. -/
theorem clock_pairs (q : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (2*k), q^j) = (1+q) * ∑ j ∈ Finset.range k, q^(2*j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    rw [pow_succ]
    ring

theorem clock_pairs_le (q : ℝ) (hq : 0 ≤ q) (k n : ℕ) (hk : 2*k ≤ n) :
    (1+q) * (∑ j ∈ Finset.range k, q^(2*j)) ≤ ∑ j ∈ Finset.range n, q^j := by
  rw [← clock_pairs]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    (fun j _ _ => pow_nonneg hq j)

#print axioms clock_pairs
#print axioms clock_pairs_le

/-- A unit-interval bound with the finite geometric sum kept at its endpoint. -/
theorem one_clock_geometric (r : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ((r : ℝ) + 1) * (1-x) * x^r ≤ 1 - x^(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hx
    have h2 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx hx1 : x^(r+1) ≤ 1) (sub_nonneg.mpr hx1)
    rw [Nat.cast_succ]
    simp only [pow_succ] at h1 h2 ⊢
    nlinarith only [h1, h2]

/-- A certificate on the unit interval extends to every finite-energy node. -/
theorem one_clock_support (r : ℕ) {x c e : ℝ} (hx : 0 ≤ x)
    (he : 0 ≤ e) (hce : c + e ≤ 1)
    (unit : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → (1-y)*(y^r-c) ≤ e*(2-y)) :
    (x^(r+1)-c)*(1-x) + (c+e)*(1-x)^2 ≤ e := by
  have bound : (1-x)*(x^r-c) ≤ e*(2-x) := by
    by_cases h : x ≤ 1
    · exact unit x hx h
    · have h1 : 1 ≤ x := le_of_lt (lt_of_not_ge h)
      have h2 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (one_le_pow₀ h1 : 1 ≤ x^r))
      have h3 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hce)
      nlinarith only [h2, h3, he]
  have h := mul_le_mul_of_nonneg_left bound hx
  rw [pow_succ]
  nlinarith only [h]

#print axioms one_clock_geometric
#print axioms one_clock_support

end WilsonMajorana.ThermalMoments
