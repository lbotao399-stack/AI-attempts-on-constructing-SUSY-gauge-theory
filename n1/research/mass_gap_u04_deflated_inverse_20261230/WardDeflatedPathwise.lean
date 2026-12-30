import XuGap.WardDeflatedPaths

/-!
# Every recorded path dominates all optimal rank errors simultaneously
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

omit [DecidableEq I] in
theorem rank_step (B : Matrix I I ℂ) {k : ℕ} (h : (B-A).rank ≤ k) :
    rankCost B k ≤ stepCost A := by
  have he := rankCost_le B h
  rwa [sub_sub_cancel] at he

theorem along (B : Matrix I I ℂ) (k q : ℕ) (h : (B-A).rank ≤ k) (p : Path I q) :
    ∏ j ∈ Finset.range q, rankCost B (k+j) ≤ record A q p := by
  induction q generalizing A k with
  | zero => simp [record]
  | succ q ih =>
    rw [Finset.prod_range_succ',Nat.add_zero,mul_comm,record]
    have hl : 0 ≤ ∏ j ∈ Finset.range q, rankCost B (k+(j+1)) :=
      Finset.prod_nonneg fun j _ => zero_le_one.trans (rankCost_one _ _)
    refine mul_le_mul (rank_step A B h) ?_ hl (stepCost_pos _).le
    have hm := ih _ (k+1) (advance_rank A B h (p 0)) (Fin.tail p)
    refine le_trans (le_of_eq ?_) hm
    exact Finset.prod_congr rfl fun j _ => congrArg (rankCost B) (by omega)

theorem path_lower (q : ℕ) (p : Path I q) : rankProduct A q ≤ record A q p := by
  simpa only [rankProduct,Nat.zero_add] using along A A 0 q (by simp) p

#print axioms XuGap.WardDeflated.rank_step
#print axioms XuGap.WardDeflated.along
#print axioms XuGap.WardDeflated.path_lower

end XuGap.WardDeflated
