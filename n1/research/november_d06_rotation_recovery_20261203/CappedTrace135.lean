import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D06CappedTrace135

/-- A finite tail interpolation guard for p=5/2. This proves the
threshold version of the large-branch L1/L^(5/2) tradeoff. -/
theorem thresholdTail (x R : ℝ) (hx : 0 ≤ x) (hR : 0 < R) :
    x^2 ≤ R*x + x^2 * Real.sqrt x / Real.sqrt R := by
  by_cases h : x ≤ R
  · have h1 := mul_le_mul_of_nonneg_right h hx
    have h2 : 0 ≤ x^2 * Real.sqrt x / Real.sqrt R := by positivity
    nlinarith
  · have hr : Real.sqrt R ≤ Real.sqrt x := Real.sqrt_le_sqrt (le_of_lt (lt_of_not_ge h))
    have h2 : x^2 ≤ x^2 * Real.sqrt x / Real.sqrt R :=
      (le_div_iff₀ (Real.sqrt_pos.2 hR)).2 (mul_le_mul_of_nonneg_left hr (sq_nonneg x))
    have h3 : 0 ≤ R*x := mul_nonneg (le_of_lt hR) hx
    linarith

/-- The actual entropy dual switches between a quadratic cost and a
linear cost at x=2Bc; do not replace every coordinate by the worse
linear price. -/
theorem capQuadratic (x B c : ℝ) (hx : 0 ≤ x) (hB : 0 < B)
    (h : x ≤ 2*B*c) : min (x^2/(4*B)) (c*x/2) = x^2/(4*B) := by
  apply min_eq_left
  apply (div_le_iff₀ (show 0 < 4*B by positivity)).2
  have hh := mul_le_mul_of_nonneg_right h hx
  nlinarith

theorem capLinear (x B c : ℝ) (hx : 0 ≤ x) (hB : 0 < B)
    (h : 2*B*c ≤ x) : min (x^2/(4*B)) (c*x/2) = c*x/2 := by
  apply min_eq_right
  apply (le_div_iff₀ (show 0 < 4*B by positivity)).2
  have hh := mul_le_mul_of_nonneg_right h hx
  nlinarith

/-- A pointwise bound combining the finite capped quadratic dual
with the actual high moment. Constants avoid loss from the cap. -/
theorem capMoment (x B c R : ℝ) (hx : 0 ≤ x) (hB : 0 < B)
    (hc : 0 < c) (hR : 0 < R) :
    x^2 ≤ (4*B+2*R/c)*min (x^2/(4*B)) (c*x/2)
             + x^2*Real.sqrt x/Real.sqrt R := by
  by_cases h : x ≤ 2*B*c
  · rw [capQuadratic x B c hx hB h]
    have h1 : 4*B*(x^2/(4*B)) = x^2 := by field_simp
    have h2 : 0 ≤ (2*R/c)*(x^2/(4*B)) := by positivity
    have h3 : 0 ≤ x^2*Real.sqrt x/Real.sqrt R := by positivity
    rw [add_mul, h1]
    linarith
  · rw [capLinear x B c hx hB (le_of_lt (lt_of_not_ge h))]
    have h1 : (2*R/c)*(c*x/2) = R*x := by field_simp
    have h2 : 0 ≤ 4*B*(c*x/2) := by positivity
    rw [add_mul, h1]
    linarith [thresholdTail x R hx hR]

/-- Finite weighted source trace bound. Here w_i can be a joint
site-counting and discrete output measure; not a formal probability
or interacting continuum proof. -/
theorem finiteCappedTrace {ι : Type*} [Fintype ι] (x w : ι → ℝ)
    (B c R I : ℝ) (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i)
    (hB : 0 < B) (hc : 0 < c) (hR : 0 < R)
    (hI : (∑ i, w i * min ((x i)^2/(4*B)) (c*x i/2)) ≤ I) :
    (∑ i, w i*(x i)^2) ≤ (4*B+2*R/c)*I +
      ∑ i, w i*((x i)^2*Real.sqrt (x i)/Real.sqrt R) := by
  have step : (∑ i, w i*(x i)^2) ≤ ∑ i, w i*((4*B+2*R/c)*min ((x i)^2/(4*B)) (c*x i/2)
      + (x i)^2*Real.sqrt (x i)/Real.sqrt R) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (capMoment (x i) B c R (hx i) hB hc hR) (hw i)
  calc
    _ ≤ _ := step
    _ = (4*B+2*R/c)*(∑ i, w i*min ((x i)^2/(4*B)) (c*x i/2)) +
        ∑ i, w i*((x i)^2*Real.sqrt (x i)/Real.sqrt R) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      have ha : 0 ≤ 4*B+2*R/c := by positivity
      exact add_le_add_left (mul_le_mul_of_nonneg_left hI ha) _

#print axioms thresholdTail
#print axioms capQuadratic
#print axioms capLinear
#print axioms capMoment
#print axioms finiteCappedTrace
end D06CappedTrace135
