import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace D06SoftStripQuotientReview131

-- For r = sqrt(etilde/e), this is the exact normalized-projection error.
theorem normalized_projection_error (r E e : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (he : 0 < e)
    (hE : E = e*(1-r^2)) :
    2*(1-r) ≤ 2*E/e := by
  rw [hE]
  rw [mul_div_assoc, mul_comm e (1-r^2), mul_div_assoc]
  rw [div_self (ne_of_gt he), mul_one]
  nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]

-- For exact square-root norms x²=2 E_j/e, y²=E_{j+1}/e,
-- the bound following the reverse triangle in the same ungated L².
theorem normalized_residual_budget (x y E0 E1 e : ℝ) (_he : 0 < e)
    (hx : x^2=2*E0/e) (hy : y^2=E1/e) :
    (x+y)^2 ≤ (4*E0+2*E1)/e := by
  have h : (x+y)^2 ≤ 2*x^2+2*y^2 := by nlinarith [sq_nonneg (x-y)]
  calc
    (x+y)^2 ≤ 2*x^2+2*y^2 := h
    _ = (4*E0+2*E1)/e := by rw [hx,hy]; ring

#print axioms normalized_projection_error
#print axioms normalized_residual_budget
end D06SoftStripQuotientReview131
