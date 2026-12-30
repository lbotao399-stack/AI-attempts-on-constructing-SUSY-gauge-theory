import XuGap.WardDeflatedRankOne
import XuGap.WardDeflatedOneStep

/-!
# A normalized finite transition on the actual residual columns
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

def advance : Option I → Matrix I I ℂ
  | none => A
  | some i => remove A (column A i)

def amount : Option I → ℝ
  | none => 1
  | some i => energy (column A i)

def stepCost := 1 + energy A

def chance (j : Option I) := amount A j / stepCost A

theorem amount_nn (j : Option I) : 0 ≤ amount A j := by
  cases j
  · exact zero_le_one
  · exact energy_nn _

omit [DecidableEq I] in
theorem stepCost_pos : 0 < stepCost A :=
  add_pos_of_pos_of_nonneg zero_lt_one (energy_nn _)

theorem chance_nn (j : Option I) : 0 ≤ chance A j :=
  div_nonneg (amount_nn A j) (stepCost_pos A).le

theorem chance_payment (j : Option I) : chance A j * stepCost A = amount A j :=
  div_mul_cancel₀ _ (stepCost_pos A).ne'

theorem chance_sum : ∑ j, chance A j = 1 := by
  unfold chance
  rw [← Finset.sum_div,Fintype.sum_option]
  simp only [amount,energy_columns]
  exact div_self (stepCost_pos A).ne'

theorem advance_rank (B : Matrix I I ℂ) {k : ℕ} (h : (B-A).rank ≤ k)
    (j : Option I) : (B - advance A j).rank ≤ k+1 := by
  cases j with
  | none => exact h.trans (Nat.le_succ _)
  | some i => exact rank_advance A B h _

theorem cost_decrease (j : Option I) : stepCost (advance A j) ≤ stepCost A := by
  cases j with
  | none => exact le_rfl
  | some i => exact add_le_add_left (remove_contract A _) _

theorem one_draw [Nonempty I] (q : ℕ) :
    ∑ j, amount A j * totalThrough (levels (advance A j)) q ≤
      totalThrough (levels A) (q+1) * ((q:ℝ)+1) := by
  rw [Fintype.sum_option]
  simpa only [amount,advance,one_mul] using one_step A q

#print axioms XuGap.WardDeflated.advance
#print axioms XuGap.WardDeflated.amount
#print axioms XuGap.WardDeflated.stepCost
#print axioms XuGap.WardDeflated.chance
#print axioms XuGap.WardDeflated.amount_nn
#print axioms XuGap.WardDeflated.stepCost_pos
#print axioms XuGap.WardDeflated.chance_nn
#print axioms XuGap.WardDeflated.chance_payment
#print axioms XuGap.WardDeflated.chance_sum
#print axioms XuGap.WardDeflated.advance_rank
#print axioms XuGap.WardDeflated.cost_decrease
#print axioms XuGap.WardDeflated.one_draw

end XuGap.WardDeflated
