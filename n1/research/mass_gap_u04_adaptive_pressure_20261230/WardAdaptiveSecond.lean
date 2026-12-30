import XuGap.WardAdaptiveMoment

/-!
# The second soft-count moment at degree sixteen
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

theorem effective_second {b : ℝ} (hb : 0 < b) :
    count A 2 b ^ 2 * pressure A 2 0 ≤ 47 * reference A 2 16 b := by
  apply effective_moment A 2 (by decide) hb 2 (by norm_num)
  have h : (2*(4*2)).factorial = 20922789888000 := by decide
  rw [h]
  norm_num

#print axioms XuGap.WardAdaptive.effective_second

end XuGap.WardAdaptive
