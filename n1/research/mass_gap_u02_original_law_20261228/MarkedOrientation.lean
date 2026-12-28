import XuGap.MarkedTop
import XuGap.SourceOrder
import XuGap.BlockShuffle

/-!
# Multiplicity and orientation of a marked quadratic factor
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {I K P : Type*} [Fintype I] [DecidableEq I]

theorem berezinTop_trans (F : (I → I) → ℂ) (τ : Perm I) :
    berezinTop (fun g => F (g ∘ τ)) = permutationWeight τ * berezinTop F := by
  rw [berezinTop,berezinTop,Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight τ)
  intro σ
  change permutationWeight σ * F (σ * τ) =
    permutationWeight τ * (permutationWeight (σ * τ) * F (σ * τ))
  rw [permutationWeight_mul,← mul_assoc,mul_left_comm (permutationWeight τ),
    permutationWeight_square,mul_one]

variable [Fintype K] [DecidableEq K] [Fintype P] [DecidableEq P]

theorem markedTop_perm (e : (K ⊕ Paired P) ≃ I) (A D : CBlock I)
    (B : Matrix K I ℂ) (p : P) (τ : Perm (Paired P)) :
    markedTop (e.trans (slotPerm e 1 τ)) A D B p =
      permutationWeight τ * markedTop e A D B p := by
  have h := berezinTop_trans (markedWord e A D B p) (slotPerm e 1 τ)
  rw [slotPerm_weight,show permutationWeight (1 : Perm K) = 1 by simp [permutationWeight],
    one_mul] at h
  rw [markedTop,markedTop,← mul_div_assoc,← h]
  rfl

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
theorem markedWord_move (e : (K ⊕ Paired P) ≃ I) (A D : CBlock I)
    (B : Matrix K I ℂ) (p : P) (τ : Perm P) :
    markedWord (e.trans (slotPerm e 1 (blockShuffle (τ,fun _ => 1)))) A D B p =
      markedWord e A D B (τ p) := by
  funext g
  simp only [markedWord,trans_apply,slotPerm_inl,Perm.one_apply,pairMark,slotPerm_inr,
    blockShuffle_apply]
  congr 2
  exact Finset.prod_equiv τ (by simp) (fun _ _ => rfl)

theorem markedTop_move (e : (K ⊕ Paired P) ≃ I) (A D : CBlock I)
    (B : Matrix K I ℂ) (p q : P) : markedTop e A D B p = markedTop e A D B q := by
  let τ := Equiv.swap q p
  have h := markedTop_perm e A D B q (blockShuffle (τ,fun _ => 1))
  rw [blockShuffle_weight,show (∏ _ : P, permutationWeight (1 : Perm (Fin 2))) = 1 by
    simp [permutationWeight],one_mul] at h
  rw [markedTop,markedWord_move,show τ q = p from swap_apply_left _ _] at h
  exact h

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
theorem markedWord_flip (e : (K ⊕ Paired P) ≃ I) (A D : CBlock I)
    (B : Matrix K I ℂ) (p : P) :
    markedWord (e.trans (slotPerm e 1 (swap (p,0) (p,1)))) A D B p =
      markedWord e A Dᵀ B p := by
  funext g
  simp only [markedWord,trans_apply,slotPerm_inl,Perm.one_apply,pairMark,slotPerm_inr,
    swap_apply_left,swap_apply_right,transpose_apply]
  congr 2
  apply Finset.prod_congr rfl
  intro q hq
  have h := Finset.ne_of_mem_erase hq
  rw [swap_apply_of_ne_of_ne (by simp [h]) (by simp [h]),
    swap_apply_of_ne_of_ne (by simp [h]) (by simp [h])]

theorem markedTop_flip (e : (K ⊕ Paired P) ≃ I) (A D : CBlock I)
    (B : Matrix K I ℂ) (p : P) :
    markedTop e A Dᵀ B p = -markedTop e A D B p := by
  have h := markedTop_perm e A D B p (swap (p,0) (p,1))
  rw [markedTop,markedWord_flip,permutationWeight,Perm.sign_swap (by simp)] at h
  simpa only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul] using h

omit [DecidableEq K] in
theorem markedTop_sub (e : (K ⊕ Paired P) ≃ I) (A D E : CBlock I)
    (B : Matrix K I ℂ) (p : P) :
    markedTop e A (D-E) B p = markedTop e A D B p - markedTop e A E B p := by
  simp only [markedTop,markedWord,berezinTop,pairMark,sub_apply,sub_mul,mul_sub,
    Finset.sum_sub_distrib,sub_div]

theorem markedTop_exterior (e : (K ⊕ Paired P) ≃ I) (A : CBlock I)
    (B : Matrix K I ℂ) (p : P) (u w : I → ℂ) :
    markedTop e A (exteriorPair u w) B p = 2 * markedTop e A (vecMulVec u w) B p := by
  have he : vecMulVec w u = (vecMulVec u w)ᵀ := by
    ext i j
    exact mul_comm _ _
  rw [exteriorPair,he,markedTop_sub,markedTop_flip,sub_neg_eq_add,two_mul]

end XuGap

#print axioms XuGap.berezinTop_trans
#print axioms XuGap.markedTop_perm
#print axioms XuGap.markedWord_move
#print axioms XuGap.markedTop_move
#print axioms XuGap.markedWord_flip
#print axioms XuGap.markedTop_flip
#print axioms XuGap.markedTop_sub
#print axioms XuGap.markedTop_exterior
