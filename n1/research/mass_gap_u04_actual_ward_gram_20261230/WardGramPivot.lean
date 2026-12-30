import XuGap.WardGramShear
import XuGap.WardGramLast

/-!
# Clearing the last column using a nonzero pairing

The new prefix can be used in the induction without any
invertibility condition on the original kernel.
-/

noncomputable section
open XuGap.OriginalMeasure
namespace XuGap.WardGram

variable {N k : ℕ} (A : Kernel N) (f : Rows N (k+2))

def column (i : Fin (k+2)) : ℂ :=
  if i = left k then 1 else -(gram A f i (right k) / gram A f (left k) (right k))

def pivot : Kernel (k+2) := shear (left k) (column A f)

theorem pivot_det : (pivot A f).det = 1 := by
  rw [pivot, shear_det]
  simp [column]

theorem pivot_last (s : Skew A) :
    mix (pivot A f) f (right k) = f (right k) := by
  rw [pivot, mix_other _ _ _ _ (left_ne k).symm]
  simp [column, (left_ne k).symm, gram_zero A f s]

theorem pivot_cleared (s : Skew A) (h : gram A f (left k) (right k) ≠ 0)
    (i : Fin (k+2)) (hi : i ≠ left k) :
    gram A (mix (pivot A f) f) i (right k) = 0 := by
  rw [gram_entry, pivot_last A f s, pivot, mix_other _ _ _ _ hi, pair_shear,
    ← gram_entry, ← gram_entry, column, if_neg hi, neg_mul, div_mul_cancel₀ _ h, add_neg_cancel]

#print axioms XuGap.WardGram.column
#print axioms XuGap.WardGram.pivot
#print axioms XuGap.WardGram.pivot_det
#print axioms XuGap.WardGram.pivot_last
#print axioms XuGap.WardGram.pivot_cleared

end XuGap.WardGram
