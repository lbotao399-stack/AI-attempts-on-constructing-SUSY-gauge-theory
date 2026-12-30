import XuGap.WardDeflatedProject

/-!
# The accumulated correction costs at most one dimension per stage
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

omit [DecidableEq I] in
theorem rank_sum (B : Matrix I I ℂ) : (A+B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank,Matrix.mulVecLin_add]
  have h : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,rfl⟩
  exact (Submodule.finrank_mono h).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem removed_rank (c : Matrix I Unit ℂ) : (A - remove A c).rank ≤ 1 := by
  have he : A - remove A c = ((energy c:ℂ)⁻¹ • c) * (cᴴ * A) := by
    rw [remove,discard,Matrix.sub_mul,Matrix.one_mul,sub_sub_cancel,Matrix.smul_mul,
      Matrix.mul_assoc,Matrix.smul_mul]
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))

theorem rank_advance (B : Matrix I I ℂ) {k : ℕ} (h : (B-A).rank ≤ k)
    (c : Matrix I Unit ℂ) : (B - remove A c).rank ≤ k+1 := by
  rw [show B - remove A c = (B - A) + (A - remove A c) by abel]
  exact (rank_sum _ _).trans (Nat.add_le_add h (removed_rank A c))

theorem remove_contract (c : Matrix I Unit ℂ) : energy (remove A c) ≤ energy A :=
  split_target _ (discard_star c) (discard_square c) _

#print axioms XuGap.WardDeflated.rank_sum
#print axioms XuGap.WardDeflated.removed_rank
#print axioms XuGap.WardDeflated.rank_advance
#print axioms XuGap.WardDeflated.remove_contract

end XuGap.WardDeflated
