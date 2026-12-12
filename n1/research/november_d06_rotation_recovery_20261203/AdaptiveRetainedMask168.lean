import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Exact finite bookkeeping, not a spectral analysis in Lean. -/
namespace D06AdaptiveRetainedMask168

theorem conflict_degree :
    6 * (6 - 1) = (30 : ℕ) ∧ (30 : ℕ) + 1 = 31 := by norm_num

theorem conditional_bochners (u v h c : ℚ) (d : v ≥ c*u)
    (m : h ≥ -2*u) :
    v + h ≥ (c-2)*u := by linarith

theorem diagonal_error (w b d : ℚ) (h : 0 ≤ w) (hbd : b ≤ d) :
    w*b ≤ w*d := by nlinarith

theorem gauge_direction_budget (a b c d : ℚ) (h : a + b ≤ c) (h' : c ≤ d) :
    a + b ≤ d := by linarith

#print axioms conflict_degree
#print axioms conditional_bochners
#print axioms diagonal_error
#print axioms gauge_direction_budget

end D06AdaptiveRetainedMask168
