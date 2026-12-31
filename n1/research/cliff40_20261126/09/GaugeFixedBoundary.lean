import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GaugeFixedBoundary

/-- A first-exit path index together with its translated boundary point
is an injective code for crossing origins. -/
theorem first_exit_card {Origins Boundary : Type*} [Fintype Origins] [Fintype Boundary]
    (d : ℕ) (code : Origins → Fin d × Boundary) (hinj : Function.Injective code) :
    Fintype.card Origins ≤ d * Fintype.card Boundary := by
  simpa using Fintype.card_le_of_injective code hinj

/-- Exact telescoping rectangle for one sequence. -/
theorem row_telescope (f : ℕ → ℕ → ℝ) (n j : ℕ) :
    ∑ i ∈ Finset.range n, (f (i+1) (j+1)-f i (j+1)-f (i+1) j+f i j)
    = f n (j+1)-f 0 (j+1)-f n j+f 0 j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Exact double telescope of rectangular finite differences.
Sequences encode successive coordinate changes in each of two blocks. -/
theorem rectangle_telescope (f : ℕ → ℕ → ℝ) (n m : ℕ) :
    (∑ j ∈ Finset.range m, ∑ i ∈ Finset.range n,
      (f (i+1) (j+1)-f i (j+1)-f (i+1) j+f i j))
    = f n m-f 0 m-f n 0+f 0 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, row_telescope]
    ring

/-- A pointwise logarithmic range controls the normalized ratio,
conditional on any probability space represented by finite masses.
The normalization denominator is between the extreme pointwise ratios. -/
theorem normalized_ratio_bounds (a z x b : ℝ) (ha : 0 < a)
    (haz : a ≤ z) (hzb : z ≤ b) (hax : a ≤ x) (hxb : x ≤ b) :
    a/b ≤ x/z ∧ x/z ≤ b/a := by
  have hz : 0 < z := lt_of_lt_of_le ha haz
  have hb : 0 < b := lt_of_lt_of_le hz hzb
  constructor
  · exact (div_le_div_iff₀ hb hz).2
      (calc a*z ≤ a*b := mul_le_mul_of_nonneg_left hzb ha.le
            _ ≤ x*b := mul_le_mul_of_nonneg_right hax hb.le)
  · exact (div_le_div_iff₀ hz ha).2
      (calc x*a ≤ b*a := mul_le_mul_of_nonneg_right hxb ha.le
            _ ≤ b*z := mul_le_mul_of_nonneg_left haz hb.le)

/-- Surface-price clean island algebra with the two paid reserves. -/
theorem tail_exponent (beta e v entropy surface : ℝ)
    (h1 : entropy ≤ beta*e*v/8) (h2 : surface ≤ beta*e*v/8) :
    -beta*e*v/2 + entropy + surface ≤ -beta*e*v/4 := by linarith

#print axioms first_exit_card
#print axioms row_telescope
#print axioms rectangle_telescope
#print axioms normalized_ratio_bounds
#print axioms tail_exponent

end GaugeFixedBoundary
