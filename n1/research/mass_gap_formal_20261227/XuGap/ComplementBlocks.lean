import XuGap.KernelMinor
import XuGap.PfaffianSign

/-!
# Complementary blocks preserved by the spin operations

Only the off-block entries from a remaining column to a selected
row must vanish. No block constraint is imposed on the quadratic
form being compressed.
-/

noncomputable section
open Matrix Equiv
open scoped ComplexConjugate
namespace XuGap

variable {I K P : Type*} [Fintype I] [Fintype K] [Fintype P]

def separatedRows (e : (K ⊕ Paired P) ≃ I) (Y : CBlock I) : Prop :=
  ∀ k p, Y (e (Sum.inl k)) (e (Sum.inr p)) = 0

omit [Fintype I] [Fintype K] [Fintype P] in
theorem remainingBlock_transpose (e : (K ⊕ Paired P) ≃ I) (A : CBlock I) :
    remainingBlock e Aᵀ = (remainingBlock e A)ᵀ := rfl

omit [Fintype I] [Fintype K] [Fintype P] in
theorem remainingBlock_bar (e : (K ⊕ Paired P) ≃ I) (A : CBlock I) :
    remainingBlock e (barBlock A) = barBlock (remainingBlock e A) := rfl

theorem remainingBlock_mul {e : (K ⊕ Paired P) ≃ I} {Y : CBlock I}
    (hy : separatedRows e Y) (A : CBlock I) :
    remainingBlock e (A * Y) = remainingBlock e A * remainingBlock e Y := by
  ext i j
  simp only [remainingBlock, submatrix_apply, mul_apply]
  rw [← e.sum_comp, Fintype.sum_sum_type]
  unfold separatedRows at hy
  simp only [hy, mul_zero, Finset.sum_const_zero, zero_add]

theorem remainingBlock_congr {e : (K ⊕ Paired P) ≃ I} {Y : CBlock I}
    (hy : separatedRows e Y) (A : CBlock I) :
    remainingBlock e (Yᵀ * A * Y) =
      (remainingBlock e Y)ᵀ * remainingBlock e A * remainingBlock e Y := by
  have h := congrArg Matrix.transpose (remainingBlock_mul hy Aᵀ)
  rw [← remainingBlock_transpose, transpose_mul, transpose_transpose, transpose_mul,
    remainingBlock_transpose, transpose_transpose] at h
  rw [remainingBlock_mul hy, h]

omit [Fintype I] [Fintype K] [Fintype P] in
theorem remainingBlock_skew (e : (K ⊕ Paired P) ≃ I) {A : CBlock I} (ha : Aᵀ = -A) :
    (remainingBlock e A)ᵀ = -remainingBlock e A := by
  rw [← remainingBlock_transpose, ha]
  rfl

theorem remainingBlock_real [DecidableEq P] {e : (K ⊕ Paired P) ≃ I}
    {A C Y : CBlock I} (hy : separatedRows e Y) (hc : Yᵀ * C * Y = C)
    (hn : orderedPf (remainingBlock e C) ≠ 0) (ha : barBlock A = Yᵀ * A * Y) :
    conj (orderedPf (remainingBlock e A)) = orderedPf (remainingBlock e A) := by
  have hd : (remainingBlock e Y).det = 1 := by
    have h := congrArg (fun M => orderedPf (remainingBlock e M)) hc
    simp only [remainingBlock_congr hy, orderedPf_congruence] at h
    exact mul_left_cancel₀ hn (h.trans (mul_one _).symm)
  rw [orderedPf_conj, ← remainingBlock_bar, ha, remainingBlock_congr hy,
    orderedPf_congruence, hd, mul_one]

end XuGap

#print axioms XuGap.remainingBlock_transpose
#print axioms XuGap.remainingBlock_bar
#print axioms XuGap.remainingBlock_mul
#print axioms XuGap.remainingBlock_congr
#print axioms XuGap.remainingBlock_skew
#print axioms XuGap.remainingBlock_real
