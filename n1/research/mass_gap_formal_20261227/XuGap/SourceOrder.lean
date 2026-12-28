import XuGap.SourceMinor

/-!
# Insertion order and the complementary minor sign

A change in the assignment of the slots carries a single global
sign. In particular coordinate insertions have the sign of the
ordered source list followed by its chosen ordered complement.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {I K P : Type*} [Fintype I] [Fintype K] [Fintype P] [DecidableEq I]

theorem sourceTop_slots (e : (K ⊕ Paired P) ≃ I) (A : CBlock I) (B : Matrix K I ℂ)
    (σ : Perm I) :
    sourceTop (e.trans σ) A B = permutationWeight σ * sourceTop e A B := by
  rw [sourceTop, sourceTop, ← mul_div_assoc]
  congr 1
  unfold berezinTop
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight σ)
  intro τ
  change permutationWeight τ * sourceWord e A B (τ * σ) =
    permutationWeight σ * (permutationWeight (τ * σ) * sourceWord e A B (τ * σ))
  rw [permutationWeight_mul, ← mul_assoc, mul_left_comm (permutationWeight σ),
    permutationWeight_square, mul_one]

theorem sourceTop_signed (e a : (K ⊕ Paired P) ≃ I) (A : CBlock I) (B : Matrix K I ℂ) :
    sourceTop e A B = permutationWeight (e.symm.trans a) * sourceTop a A B := by
  have h := sourceTop_slots e A B (e.symm.trans a)
  rw [show e.trans (e.symm.trans a) = a by ext x; simp] at h
  rw [h, ← mul_assoc, permutationWeight_square, one_mul]

variable [DecidableEq K] [DecidableEq P]

theorem sourceTop_minor (e a : (K ⊕ Paired P) ≃ I) (A : CBlock I) :
    sourceTop e A (selectedRows a) =
      permutationWeight (e.symm.trans a) * orderedPf (remainingBlock a A) := by
  rw [sourceTop_signed e a, selectedRows_minor]

theorem sourceTop_permute (e : (K ⊕ Paired P) ≃ I) (A : CBlock I)
    (B : Matrix K I ℂ) (π : Perm K) :
    sourceTop e A (B.submatrix π id) = permutationWeight π * sourceTop e A B := by
  have hw : sourceWord e A (B.submatrix π id) =
      sourceWord (e.trans (slotPerm e π.symm 1)) A B := by
    funext g
    simp only [sourceWord, trans_apply, slotPerm_inl, slotPerm_inr, Perm.one_apply]
    congr 1
    unfold linearWord
    apply Fintype.prod_equiv π
    intro k
    simp only [π.symm_apply_apply]
    rfl
  rw [sourceTop, hw, ← sourceTop, sourceTop_slots, slotPerm_weight,
    show permutationWeight (1 : Perm (Paired P)) = 1 by simp [permutationWeight],
    mul_one, show permutationWeight π.symm = permutationWeight π by
      rw [permutationWeight, permutationWeight, Perm.sign_symm]]

theorem sourceTop_repeat (e : (K ⊕ Paired P) ≃ I) (A : CBlock I)
    (B : Matrix K I ℂ) {a b : K} (hab : a ≠ b) (he : B a = B b) :
    sourceTop e A B = 0 := by
  have hs : B.submatrix (swap a b) id = B := by
    ext k i
    change B (swap a b k) i = B k i
    by_cases ha : k = a
    · rw [ha, swap_apply_left, he]
    by_cases hb : k = b
    · rw [hb, swap_apply_right, he]
    rw [swap_apply_of_ne_of_ne ha hb]
  have ht := sourceTop_permute e A B (swap a b)
  rw [hs, permutationWeight, Perm.sign_swap hab] at ht
  have h : (2 : ℂ) * sourceTop e A B = 0 := by
    norm_num at ht
    exact (two_mul _).trans (eq_neg_iff_add_eq_zero.mp ht)
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

end XuGap

#print axioms XuGap.sourceTop_slots
#print axioms XuGap.sourceTop_signed
#print axioms XuGap.sourceTop_minor
#print axioms XuGap.sourceTop_permute
#print axioms XuGap.sourceTop_repeat
