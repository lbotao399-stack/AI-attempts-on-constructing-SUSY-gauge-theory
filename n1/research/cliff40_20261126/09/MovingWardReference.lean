import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MovingWardReference
/-- Numerical self-map reserve for the genuine small critical equation. -/
theorem ball_selfmap {c r q rem total : ℝ}
    (hr : 0 ≤ r) (hc : c ≤ r/2) (hq : q ≤ 1/2)
    (hm : rem ≤ q*r) (ht : total ≤ c+rem) :
    total ≤ r := by
  have h := mul_le_mul_of_nonneg_right hq hr
  linarith

/-- If the mean is inside half the comparison radius, an exit from its
moving chart forces an exit from the original deterministic lift. -/
theorem moving_exit {actual mean difference r : ℝ}
    (hm : mean ≤ r/2) (ht : difference ≤ actual+mean)
    (he : r < difference) : r/2 < actual := by linarith

/-- Exponential collar convolution can use one reserve for the boundary
distance and one for summing the intermediate kernel. -/
theorem split_decay {a d₁ d₂ D : ℝ}
    (ha : 0 ≤ a) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (h : D ≤ d₁+d₂) :
    Real.exp (-a*(d₁+d₂)) ≤
      Real.exp (-(a/2)*D) * Real.exp (-(a/2)*d₁) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg ha hd₂, mul_nonneg ha (sub_nonneg.mpr h)]

/-- Three-terminal star reserve for the actual first inverse derivative. -/
theorem three_terminal_decay {a dx dz db D : ℝ}
    (ha : 0 ≤ a) (hz : 0 ≤ dz) (hb : 0 ≤ db)
    (h : D ≤ dx+dz+db) :
    Real.exp (-a*(dx+dz+db)) ≤
      Real.exp (-(a/2)*D) * Real.exp (-(a/2)*dx) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg ha hz, mul_nonneg ha hb, mul_nonneg ha (sub_nonneg.mpr h)]

/-- Gaussian linearization retains the nonzero mean-mean term. This is
the exact finite scalar expansion behind the matrix cross-term cancellation. -/
theorem centered_product {m n b c EX EY EXY : ℝ}
    (hx : EX=0) (hy : EY=0) :
    m*n + m*c*EY + n*b*EX + b*c*EXY = m*n+b*c*EXY := by
  simp [hx,hy]

#print axioms ball_selfmap
#print axioms moving_exit
#print axioms split_decay
#print axioms three_terminal_decay
#print axioms centered_product
end MovingWardReference
