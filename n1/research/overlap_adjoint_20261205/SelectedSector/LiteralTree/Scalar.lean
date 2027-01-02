import LiteralTree.Rotate

/-! Separate numerical estimates from the dependent indexing of the T0 geometry. -/
namespace XuGap.LiteralTree
noncomputable section
open scoped BigOperators

theorem outer {u v w p q d s : ℝ} (hd : 0 ≤ d)
    (hu : u ≤ p*s) (hv : v ≤ q*s) (hw : 2*w ≤ v) :
    3*u + (2*w + 2*v/d) ≤ (3*p+(1+2/d)*q)*s := by
  refine (add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 3))
    (add_le_add (hw.trans hv) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2)) hd))).trans (le_of_eq ?_)
  ring

theorem inner {u p q d s : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (hu : u ≤ p*s) : 3*u ≤ (3*p+(1+2/d)*q)*s := by
  rw [add_mul,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 3)).trans
    (le_add_of_nonneg_right (by positivity))

end
end XuGap.LiteralTree
#print axioms XuGap.LiteralTree.outer
#print axioms XuGap.LiteralTree.inner
