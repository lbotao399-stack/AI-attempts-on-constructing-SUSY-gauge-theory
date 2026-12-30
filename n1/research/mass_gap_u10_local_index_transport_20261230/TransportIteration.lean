import Mathlib

/-! The marked coefficient occurs once, including every scalar emitted before stopping. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {V S C : ℕ → ℝ} {n : ℕ}

def combined (V S : ℕ → ℝ) (k : ℕ) := V k + ∑ j ∈ Finset.range k, S j

def expense (C : ℕ → ℝ) (k : ℕ) := ∑ j ∈ Finset.range k, C j

theorem retain_history (he : ∀ j < n, 0 ≤ S j)
    (hc : ∀ j < n, 0 ≤ C j)
    (h : ∀ j < n, V (j+1) + S j ≤ Real.exp (C j) * V j) :
    combined V S n ≤ Real.exp (expense C n) * V 0 := by
  induction n with
  | zero => simp [combined,expense]
  | succ n ih =>
    have hl := ih (fun j hj => he j (Nat.lt_succ_of_lt hj))
      (fun j hj => hc j (Nat.lt_succ_of_lt hj))
      (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hh : (∑ j ∈ Finset.range n, S j) ≤ Real.exp (C n)*(∑ j ∈ Finset.range n, S j) :=
      le_mul_of_one_le_left (Finset.sum_nonneg (fun j hj =>
        he j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))))
        (Real.one_le_exp_iff.mpr (hc n n.lt_succ_self))
    have ha := h n n.lt_succ_self
    unfold combined at *
    rw [Finset.sum_range_succ]
    unfold expense at *
    rw [Finset.sum_range_succ, add_comm,Real.exp_add]
    linarith only [hh,ha,mul_le_mul_of_nonneg_left hl (Real.exp_pos (C n)).le]

theorem charge_stopping {K : ℝ} (he : ∀ j < n, 0 ≤ S j)
    (hk : 0 ≤ K) :
    combined (fun j => Real.exp K * V j) S n ≤ Real.exp K * combined V S n := by
  have h : 0 ≤ ∑ j ∈ Finset.range n, S j :=
    Finset.sum_nonneg (fun j hj => he j (Finset.mem_range.mp hj))
  unfold combined
  rw [mul_add]
  exact add_le_add le_rfl (le_mul_of_one_le_left h (Real.one_le_exp_iff.mpr hk))

theorem sum_schedule {q : ℝ} (h : ∀ j < n, C j ≤ q) : expense C n ≤ n*q := by
  unfold expense
  simpa using Finset.sum_le_sum (s := Finset.range n) (g := fun _ => q)
    (fun j hj => h j (Finset.mem_range.mp hj))

#print axioms XuGap.LocalIndex.combined
#print axioms XuGap.LocalIndex.expense
#print axioms XuGap.LocalIndex.retain_history
#print axioms XuGap.LocalIndex.charge_stopping
#print axioms XuGap.LocalIndex.sum_schedule

end XuGap.LocalIndex
end
