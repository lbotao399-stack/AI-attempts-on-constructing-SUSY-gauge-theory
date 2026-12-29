import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-component estimates for a sum of coefficient vectors
-/

namespace XuGap.OriginalMeasure.Occupied.Mass

variable {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
include ha hb hc hd

theorem root_pair : √(a*c) + √(b*d) ≤ √((a+b)*(c+d)) := by
  have h : 2 * (√(a*c) * √(b*d)) ≤ a*d + b*c := by
    rw [← Real.sqrt_mul (mul_nonneg ha hc),show a*c*(b*d) = a*d*(b*c) by ring,
      Real.sqrt_mul (mul_nonneg ha hd)]
    nlinarith [sq_nonneg (√(a*d) - √(b*c)),Real.sq_sqrt (mul_nonneg ha hd),
      Real.sq_sqrt (mul_nonneg hb hc)]
  apply (sq_le_sq₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)).mp
  rw [add_sq,Real.sq_sqrt (mul_nonneg ha hc),Real.sq_sqrt (mul_nonneg hb hd),
    Real.sq_sqrt (mul_nonneg (add_nonneg ha hb) (add_nonneg hc hd))]
  linarith

theorem root_mix {t : ℝ} (ht : 0 ≤ t) :
    √(a*c) + t*√(b*d) ≤ √((a+t*b)*(c+t*d)) := by
  have h := root_pair ha (mul_nonneg ht hb) hc (mul_nonneg ht hd)
  rwa [show t*b*(t*d) = t^2*(b*d) by ring,
    Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht] at h

theorem root_triangle {x y : ℝ}
    (h : √x ≤ √a + √c) (k : √y ≤ √b + √d) :
    √(x+y) ≤ √(a+b) + √(c+d) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_⟩
  have hx := (Real.sqrt_le_iff.mp h).2
  have hy := (Real.sqrt_le_iff.mp k).2
  rw [add_sq,Real.sq_sqrt ha,Real.sq_sqrt hc] at hx
  rw [add_sq,Real.sq_sqrt hb,Real.sq_sqrt hd] at hy
  rw [add_sq,Real.sq_sqrt (add_nonneg ha hb),Real.sq_sqrt (add_nonneg hc hd)]
  have h' := root_pair ha hb hc hd
  rw [Real.sqrt_mul ha,Real.sqrt_mul hb,Real.sqrt_mul (add_nonneg ha hb)] at h'
  linarith

#print axioms XuGap.OriginalMeasure.Occupied.Mass.root_pair
#print axioms XuGap.OriginalMeasure.Occupied.Mass.root_mix
#print axioms XuGap.OriginalMeasure.Occupied.Mass.root_triangle

end XuGap.OriginalMeasure.Occupied.Mass
