import XuGap.WardGramLast

/-!
# The same deletion in the determinant and the Ward identity
-/

noncomputable section
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.WardGram

variable {N k : ℕ} (A : Kernel N)

theorem gram_drop (g : Rows N k) (u v : Row N) :
    (gram A (appendRows g u v)).submatrix (Fin.castAdd 2) (Fin.castAdd 2) =
      gram A g := by
  ext i j
  rw [Matrix.submatrix_apply,gram_entry,gram_entry,append_left,append_left]

theorem pair_end (g : Rows N k) (u v : Row N) :
    gram A (appendRows g u v) (left k) (right k) = pair A u v := by
  rw [gram_entry]
  change pair A (appendRows g u v (Fin.natAdd k (0 : Fin 2)))
    (appendRows g u v (Fin.natAdd k (1 : Fin 2))) = _
  rw [append_right,append_right]
  rfl

variable [NeZero N]

theorem cleared_word (s : Skew A) (g : Rows N k) (u v : Row N)
    (hc : ∀ i ≠ left k, gram A (appendRows g u v) i (right k) = 0) :
    value A (appendRows g u v) = pair A u v * value A g := by
  have h (j : Fin k) : pair A (g j) v = 0 := by
    have hj : Fin.castAdd 2 j ≠ left k := by
      intro he
      have e : j.val = k := congrArg Fin.val he
      exact j.isLt.ne e
    have w := hc (Fin.castAdd 2 j) hj
    rw [gram_entry,append_left] at w
    change pair A (g j) (appendRows g u v (Fin.natAdd k (1 : Fin 2))) = 0 at w
    rw [append_right] at w
    exact w
  rw [value_append A g s]
  simp [h]

theorem cleared (s : Skew A) (f : Rows N (k+2))
    (hc : ∀ i ≠ left k, gram A f i (right k) = 0)
    (ih : ∀ g : Rows N k, Formula A g) : Formula A f := by
  obtain ⟨g,u,v,rfl⟩ := append_split f
  unfold Formula
  rw [cleared_word A s g u v hc, mul_pow, show value A g ^ 2 = _ from ih g,
    det_last_pair _ (gram_skew A _ s) hc, pair_end, gram_drop, mul_assoc]

#print axioms XuGap.WardGram.gram_drop
#print axioms XuGap.WardGram.pair_end
#print axioms XuGap.WardGram.cleared_word
#print axioms XuGap.WardGram.cleared

end XuGap.WardGram
