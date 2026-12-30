import GroupedPaths.CompleteTable
import Mathlib.Analysis.Real.Sqrt

/-! The smaller per-letter cost uses the same h as the finite proof. The amount consumed by open slots and sends saturates the budget. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
variable {s b h : ℝ} (hs : 0 ≤ s) (hb : 0 < b) (hh : 0 < h)

include hs hb in
theorem root_pos (hh : 0 < h) : 0 < (s + Real.sqrt (s^2 + 4*b/h^2))/2 := by
  positivity

include hs hb hh in
theorem root_budget :
    s + b / (((s + Real.sqrt (s^2 + 4*b/h^2))/2)*h^2) =
      (s + Real.sqrt (s^2 + 4*b/h^2))/2 := by
  have hr := root_pos hs hb hh
  have sq := Real.sq_sqrt (by positivity : 0 ≤ s^2 + 4*b/h^2)
  rw [mul_comm _ (h^2), div_mul_eq_div_div]
  rw [add_comm, ← eq_sub_iff_add_eq, div_eq_iff hr.ne']
  rw [mul_div_assoc] at sq ⊢
  nlinarith only [sq]

include hs hb hh in
theorem root_saves :
    (s + Real.sqrt (s^2 + 4*b/h^2))/2 ≤ s + Real.sqrt b / h ∧
    s + Real.sqrt b / h < s + 2 * (Real.sqrt b / h) := by
  have u : 0 < Real.sqrt b / h := by positivity
  have u2 : (Real.sqrt b / h)^2 = b/h^2 := by rw [div_pow, Real.sq_sqrt hb.le]
  have le : Real.sqrt (s^2 + 4*b/h^2) ≤ s + 2*(Real.sqrt b/h) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_div_assoc 4, ← u2]
    nlinarith only [mul_nonneg hs u.le]
  constructor <;> linarith

include hs hb hh in
theorem least_budget {r : ℝ} (hr : 0 < r) (pass : s + b/(r*h^2) ≤ r) :
    (s + Real.sqrt (s^2 + 4*b/h^2))/2 ≤ r := by
  have hq := root_budget hs hb hh
  by_contra! bad
  have cmp := div_le_div_of_nonneg_left hb.le (mul_pos hr (sq_pos_of_pos hh))
    (mul_le_mul_of_nonneg_right bad.le (sq_nonneg h))
  linarith only [cmp, bad, pass, hq]

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.root_pos
#print axioms XuGap.GroupedPaths.root_budget
#print axioms XuGap.GroupedPaths.root_saves
#print axioms XuGap.GroupedPaths.least_budget
