import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CellPairs
set_option maxHeartbeats 1000000


/-!
Bounds for the absolute value of the exponent of the fine spacing.
Each ordinary mutual pair is charged twice in a single positive
sum. The optional marked label pays a lower power.
-/

theorem paired_integral {e : ℝ} (h : 0 < e) :
    (3 - 2*e) + (1 - 2*e) < 4 := by linarith

theorem collision_price {J n M pairs e : ℝ}
    (positive : 1 ≤ J) (order : n ≤ M + 1)
    (pay : pairs ≤ J) (light : 0 ≤ e) (small : 256 * (M+1) * e ≤ 1) :
    1 / 16 ≤ 17 * J / 8 - 2 * pairs - 2 * e * n := by
  linarith [mul_le_mul_of_nonneg_left order light]

theorem independent_price {m M l r j e : ℝ}
    (cut : 33 + 4 * M ≤ 17 * j)
    (total : m ≤ M) (split : 2 * (l+r) ≤ m)
    (small : 256 * (M+1) * e ≤ 1) :
    1 / 16 ≤ 17 * j / 8 - 4 - l - r - 2 * e * (M+1) := by
  linarith

theorem disjoint_charge (m n p q : ℕ)
    (left : 2*p ≤ m) (right : 2*q ≤ n) :
    p + q ≤ (m+n)/2 := by omega

theorem position_power (d : ℕ) (e : ℝ) :
    (d : ℝ) + (3 - 2*e) * d = 4*d - 2*e*d := by ring

#print axioms Overlap.CellPairs.paired_integral
#print axioms Overlap.CellPairs.collision_price
#print axioms Overlap.CellPairs.independent_price
#print axioms Overlap.CellPairs.disjoint_charge
#print axioms Overlap.CellPairs.position_power

end Overlap.CellPairs
