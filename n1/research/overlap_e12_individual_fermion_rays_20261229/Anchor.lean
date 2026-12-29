import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Rays
set_option maxHeartbeats 1000000

/-!
The prefix left after projecting a passive equal-anchor pair
has vanishing diameter relative to the measured grid spacing.
At most one grid vertex can be close. Use physical distance
on a chosen periodic lift, or any metric with a separated grid.
-/

variable {X : Type*} [MetricSpace X]

theorem one_near {Y A B : X} {r h : ℝ} (gap : 2*r < h)
    (sep : A ≠ B → h ≤ dist A B) (ha : dist A Y ≤ r) (hb : dist B Y ≤ r) :
    A = B := by
  by_contra ne
  have t := dist_triangle A Y B
  rw [dist_comm Y B] at t
  linarith [sep ne]

theorem far_grid {Y z w x : X} {h r R : ℝ}
    (hray : dist z Y ≤ r) (cell : dist w x ≤ h)
    (far : r + R + h < dist x Y) : R < dist w z := by
  have a := dist_triangle x w Y
  have b := dist_triangle w z Y
  rw [dist_comm x w] at a
  linarith

theorem near_grid {Y z w x : X} {h r R : ℝ}
    (hray : dist z Y ≤ r) (cell : dist w x ≤ h)
    (hit : dist w z ≤ R) : dist x Y ≤ r + R + h := by
  have a := dist_triangle x w Y
  have b := dist_triangle w z Y
  rw [dist_comm x w] at a
  linarith

/-- A short row with side at most y^100 has cost y^(200·10⁻⁹)
    from h^(3-2p₀). The remaining losses may use 1/20 of a power. -/
theorem short_margin :
    (-1/2 : ℚ) + 202/1000000000 + 1/20 < -2/5 := by norm_num

theorem tail_margin :
    (200+6 : ℚ) + 300*(1-2*(3/2-1/1000000000)) < -393 := by norm_num

theorem middle_margin (y : ℝ) (hy : 1 ≤ y) :
    y ^ 6 * y ^ 60 * (y ^ 100)⁻¹ ≤ (y ^ 34)⁻¹ := by
  have hp : y ≠ 0 := by linarith
  rw [← pow_add, show (100 : ℕ) = (6+60)+34 by norm_num, pow_add y (6+60) 34]
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp), one_mul]

#print axioms Overlap.Rays.one_near
#print axioms Overlap.Rays.far_grid
#print axioms Overlap.Rays.near_grid
#print axioms Overlap.Rays.short_margin
#print axioms Overlap.Rays.tail_margin
#print axioms Overlap.Rays.middle_margin

end Overlap.Rays
