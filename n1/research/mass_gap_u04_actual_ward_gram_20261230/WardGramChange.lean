import XuGap.WardGramForm

/-!
# Changing the list of equation rows

The change acts on the list, not on the full physical matrix.
It has the small determinant on the word and its square on the
Gram determinant.
-/

noncomputable section
open scoped Matrix
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.WardGram

variable {N k : ℕ} (A : Kernel N) (f : Rows N k) (D : Kernel k)

def mix (D : Kernel k) (f : Rows N k) : Rows N k := D * Matrix.of f

theorem mix_order : Matrix.of (mix D f) = D * Matrix.of f := rfl

theorem order_change : Matrix.of (changeRows A f) = Matrix.of f * A := by
  ext i j
  rw [Matrix.mul_apply_eq_vecMul]
  rfl

theorem gram_mix : gram A (mix D f) = D * gram A f * Dᵀ := by
  simp only [gram, mix_order, Matrix.transpose_mul, Matrix.mul_assoc]

theorem det_mix : (gram A (mix D f)).det = (gram A f).det * D.det ^ 2 := by
  rw [gram_mix, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

variable [NeZero N]

theorem value_mix : value A (mix D f) = value A f * D.det := by
  have h := frame_det A (changeRows A f) Dᵀ
  rw [Matrix.det_transpose] at h
  refine Eq.trans ?_ h
  unfold value
  congr 1
  funext j
  change Matrix.of (changeRows A (mix D f)) j = D j ᵥ* Matrix.of (changeRows A f)
  rw [order_change, mix_order, order_change, Matrix.mul_assoc, Matrix.mul_apply_eq_vecMul]

theorem recover (hu : D.det ≠ 0) (h : Formula A (mix D f)) : Formula A f := by
  unfold Formula at h ⊢
  rw [value_mix, mul_pow, det_mix] at h
  apply mul_right_cancel₀ (pow_ne_zero 2 hu)
  exact h.trans (by ring)

theorem swapped (i j : Fin k) (h : Formula A (f ∘ Equiv.swap i j)) : Formula A f := by
  by_cases e : i = j
  · subst j
    simpa using h
  have eq : gram A (f ∘ Equiv.swap i j) =
      (gram A f).submatrix (Equiv.swap i j) (Equiv.swap i j) := by
    ext a b
    rw [Matrix.submatrix_apply, gram_entry, gram_entry]
    rfl
  have hv : value A (f ∘ Equiv.swap i j) = -value A f :=
    (alternatingWord A k).map_swap (changeRows A f) e
  unfold Formula at h
  rw [hv, neg_sq, eq, Matrix.det_submatrix_equiv_self] at h
  exact h

#print axioms XuGap.WardGram.mix
#print axioms XuGap.WardGram.mix_order
#print axioms XuGap.WardGram.order_change
#print axioms XuGap.WardGram.gram_mix
#print axioms XuGap.WardGram.det_mix
#print axioms XuGap.WardGram.value_mix
#print axioms XuGap.WardGram.recover
#print axioms XuGap.WardGram.swapped

end XuGap.WardGram
