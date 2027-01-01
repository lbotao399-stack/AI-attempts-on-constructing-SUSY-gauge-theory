import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Exact finite address-fiber positive pre-sum. Actual
numbered labels remain distinct; no sum of different chart
suprema inferred. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {L A:Type*}[Fintype L][Fintype A][DecidableEq A]

def actualOldTargetFiberPrice432(addr:L→A)(price:L→ℝ)(a:A):ℝ:=
  ∑l:L,if addr l=a then price l else 0

theorem actualOldTargetFiberPriceNonnegative432(addr:L→A)(price:L→ℝ)
    (hp:∀l,0≤price l)(a:A):0≤actualOldTargetFiberPrice432 addr price a:=by
  unfold actualOldTargetFiberPrice432
  exact Finset.sum_nonneg (fun l _=>by split <;> simp [hp])

theorem actualOldTargetFiberPriceSum432(addr:L→A)(price:L→ℝ)(weight:A→ℝ):
    (∑a:A,weight a*actualOldTargetFiberPrice432 addr price a)=
      ∑l:L,weight (addr l)*price l:=by
  classical
  unfold actualOldTargetFiberPrice432
  simp_rw [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp

end
end Step17Source.Occupied.Marked
