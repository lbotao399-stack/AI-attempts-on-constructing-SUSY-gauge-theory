import XuGap.WardGramForm

/-!
# Removing the final pair by two successive cofactor expansions
-/

noncomputable section
open XuGap.OriginalMeasure
namespace XuGap.WardGram

def left (k : ℕ) : Fin (k+2) := (Fin.last k).castSucc

def right (k : ℕ) : Fin (k+2) := Fin.last (k+1)

theorem left_ne (k : ℕ) : left k ≠ right k :=
  (Fin.castSucc_lt_last (Fin.last k)).ne

variable {k : ℕ}

theorem lift_last :
    (left k).succAbove (Fin.last k) = right k := by
  unfold left
  rw [Fin.succAbove_of_le_castSucc _ _ (le_refl _)]
  rfl

theorem lift_initial (i : Fin k) :
    (left k).succAbove i.castSucc = Fin.castAdd 2 i := by
  rw [Fin.succAbove_of_castSucc_lt]
  · rfl
  · exact Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last i)

theorem det_last_pair (M : Kernel (k+2)) (h : Skew M)
    (hc : ∀ i ≠ left k, M i (right k) = 0) :
    M.det = M (left k) (right k) ^ 2 *
      (M.submatrix (Fin.castAdd 2) (Fin.castAdd 2)).det := by
  let B := M.submatrix (left k).succAbove Fin.castSucc
  have row (j : Fin (k+1)) : B (Fin.last k) j = -M j.castSucc (right k) := by
    simp only [B,Matrix.submatrix_apply,lift_last]
    exact h _ _
  have cut : B.submatrix Fin.castSucc Fin.castSucc =
      M.submatrix (Fin.castAdd 2) (Fin.castAdd 2) := by
    ext i j
    simp only [B,Matrix.submatrix_apply,lift_initial]
    rfl
  have bottom : B.det = -M (left k) (right k) *
      (M.submatrix (Fin.castAdd 2) (Fin.castAdd 2)).det := by
    rw [Matrix.det_succ_row B (Fin.last k), Finset.sum_eq_single (Fin.last k)]
    · rw [Fin.succAbove_last, cut, row, ← two_mul, pow_mul]
      simp [left]
    · intro j _ hj
      have hn : j.castSucc ≠ left k := fun e => hj (Fin.castSucc_injective _ e)
      rw [row, hc _ hn, neg_zero, mul_zero, zero_mul]
    · simp
  rw [Matrix.det_succ_column M (right k), Finset.sum_eq_single (left k)]
  · have e : (-1 : ℂ) ^ ((left k).val + (right k).val) = -1 := by
      change (-1 : ℂ) ^ (k + (k+1)) = -1
      rw [← add_assoc, ← two_mul, pow_succ, pow_mul]
      simp
    rw [e, show (right k).succAbove = Fin.castSucc from Fin.succAbove_last]
    change -1 * M (left k) (right k) * B.det = _
    rw [bottom]
    ring
  · intro i _ hi
    rw [hc i hi, mul_zero, zero_mul]
  · simp

#print axioms XuGap.WardGram.left
#print axioms XuGap.WardGram.right
#print axioms XuGap.WardGram.left_ne
#print axioms XuGap.WardGram.lift_last
#print axioms XuGap.WardGram.lift_initial
#print axioms XuGap.WardGram.det_last_pair

end XuGap.WardGram
