import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
/-! The literal finite real negative-log bank appears exactly once in
its complex exponential product. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {J:Type}[Fintype J]
theorem actualOldNativeRealExpNegCompleteProduct432(f:J→ℝ):
    (∏j:J,Complex.exp (-(f j:ℂ)))=Complex.exp (-((∑j:J,f j:ℝ):ℂ)):=by
  rw [←Complex.exp_sum,Finset.sum_neg_distrib,Complex.ofReal_sum]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRealExpNegCompleteProduct432
