import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace D06R129RootScore

/-- Local trace weighted AM–GM, not a commutation claim. -/
theorem weighted_entry (a b z : ℝ) (hz : 0 ≤ z) :
    a*b*z ≤ ((a^2 + b^2)/2)*z := by
  apply mul_le_mul_of_nonneg_right _ hz
  nlinarith [sq_nonneg (a-b)]

theorem regularized_min (x e : ℝ) (hx : 0 < x) (he : 0 < e) :
    min (x/e^2) (1/x) ≤ 2/(x+e) := by
  rcases le_total x e with h|h
  · apply (min_le_left _ _).trans
    apply (div_le_div_iff₀ (by positivity : 0 < e^2) (by positivity : 0 < x+e)).2
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr h),
      mul_nonneg he.le (sub_nonneg.mpr h)]
  · apply (min_le_right _ _).trans
    apply (div_le_div_iff₀ hx (by positivity : 0 < x+e)).2
    linarith

theorem reciprocal_secant (x y e : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 < e) :
    (1/(x+e)) - (1/(y+e)) = (y-x)/((x+e)*(y+e)) := by
  have h1 : x+e ≠ 0 := ne_of_gt (by positivity)
  have h2 : y+e ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

theorem opposite_sign_multiplier (x y e : ℝ) (_hx : 0 ≤ x) (_hy : 0 ≤ y)
    (_he : 0 < e) (h : e ≤ x+y) :
    x+y+2*e ≤ 3*(x+y) := by linarith

theorem opposite_small_product (x y e : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : 0 < e) (h : x+y ≤ e) :
    (x+e)*(y+e) ≤ 4*e^2 := by
  have h1 : x+e ≤ 2*e := by linarith
  have h2 : y+e ≤ 2*e := by linarith
  calc
    _ ≤ (2*e)*(2*e) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

theorem geo_half (n : ℕ) :
    (∑ j ∈ Finset.range n, (1/2 : ℝ)^j) = 2*(1-(1/2 : ℝ)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem geo_quarter (n : ℕ) :
    (∑ j ∈ Finset.range n, (1/4 : ℝ)^j) = (4/3)*(1-(1/4 : ℝ)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem dyadic_first (n : ℕ) (a c : ℝ) (hc : 0 ≤ c) :
    (∑ j ∈ Finset.range n, (a+c*(1/2 : ℝ)^j)) ≤ n*a+2*c := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, geo_half]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpow : 0 ≤ (1/2 : ℝ)^n := by positivity
  nlinarith [mul_nonneg hc hpow]

theorem dyadic_second (n : ℕ) (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (∑ j ∈ Finset.range n, (a*(1/2 : ℝ)^j+c*(1/4 : ℝ)^j))
       ≤ 2*a+(4/3)*c := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, geo_half, geo_quarter]
  have h1 : 0 ≤ (1/2 : ℝ)^n := by positivity
  have h2 : 0 ≤ (1/4 : ℝ)^n := by positivity
  nlinarith [mul_nonneg ha h1, mul_nonneg hc h2]

/-- Direct entropy optimizer algebra, with amplitude checked separately. -/
theorem entropy_dual (a B D : ℝ) (hB : 0 < B)
    (h : a*(a/(2*B)) ≤ B*(a/(2*B))^2 + D) :
    a^2 ≤ 4*B*D := by
  have hmult := mul_le_mul_of_nonneg_right h (show 0 ≤ 4*B by positivity)
  have heq1 : (a*(a/(2*B)))*(4*B) = 2*a^2 := by field_simp [ne_of_gt hB]; norm_num
  have heq2 : (B*(a/(2*B))^2+D)*(4*B) = a^2+4*B*D := by field_simp [ne_of_gt hB]; norm_num; ring
  rw [heq1, heq2] at hmult
  linarith

#print axioms weighted_entry
#print axioms regularized_min
#print axioms reciprocal_secant
#print axioms opposite_sign_multiplier
#print axioms opposite_small_product
#print axioms geo_half
#print axioms geo_quarter
#print axioms dyadic_first
#print axioms dyadic_second
#print axioms entropy_dual
end D06R129RootScore
