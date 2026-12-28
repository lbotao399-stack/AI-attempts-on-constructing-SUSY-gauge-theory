import XuGap.MarkedOrientation
import XuGap.OrderedSlots

/-!
# Extract the first pair as two consecutive appended rows
-/

noncomputable section
open Matrix Equiv
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {N k r : ℕ}

def appendedRows {I : Type*} (B : Matrix (Fin k) I ℂ) (u w : I → ℂ) :
    Matrix (Fin (k+2)) I ℂ := Fin.append B ![u,w]

theorem erase_zero_product (f : Fin (r+1) → ℂ) :
    ∏ i ∈ Finset.univ.erase (0 : Fin (r+1)), f i = ∏ i : Fin r, f i.succ := by
  rw [Fin.univ_succ,Finset.erase_cons,Finset.prod_map]
  rfl

theorem markedWord_zero (h : k + (r+1)*2 = N) (h' : k+2 + r*2 = N)
    (A : CBlock (Fin N)) (B : Matrix (Fin k) (Fin N) ℂ) (u w : Fin N → ℂ) :
    markedWord (wordSlots h) A (vecMulVec u w) B 0 =
      sourceWord (wordSlots h') A (appendedRows B u w) := by
  have hl (i : Fin k) : wordSlots h' (.inl (Fin.castAdd 2 i)) = wordSlots h (.inl i) :=
    Fin.ext rfl
  have hr (a : Fin 2) :
      wordSlots h' (.inl (Fin.natAdd k a)) = wordSlots h (.inr (0,a)) := by
    apply Fin.ext
    rw [wordSlots_row,wordSlots_pair,Fin.val_zero,mul_zero,add_zero]
    rfl
  have hs (p : Fin r) (a : Fin 2) :
      wordSlots h' (.inr (p,a)) = wordSlots h (.inr (p.succ,a)) := by
    apply Fin.ext
    rw [wordSlots_pair,wordSlots_pair,Fin.val_succ]
    omega
  funext g
  simp only [markedWord,sourceWord,linearWord,pairMark,vecMulVec_apply,pairingWord]
  rw [erase_zero_product,Fin.prod_univ_add (a := k) (b := 2),Fin.prod_univ_two]
  simp only [appendedRows,Fin.append_left,Fin.append_right,hl,hr,hs,Matrix.cons_val_zero,
    Matrix.cons_val_one,mul_assoc]

theorem pairFactor_fin_succ (r : ℕ) :
    pairFactor (Fin (r+1)) = (r+1 : ℂ) * 2 * pairFactor (Fin r) := by
  simp only [pairFactor,Fintype.card_fin,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    pow_succ]
  ring

theorem markedTop_all (h : k + (r+1)*2 = N) (h' : k+2 + r*2 = N)
    (A : CBlock (Fin N)) (B : Matrix (Fin k) (Fin N) ℂ) (u w : Fin N → ℂ) :
    (∑ p, markedTop (wordSlots h) A (exteriorPair u w) B p) =
    sourceTop (wordSlots h') A (appendedRows B u w) := by
  simp_rw [fun p => markedTop_move (wordSlots h) A (exteriorPair u w) B p 0]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,markedTop_exterior,
    markedTop,markedWord_zero h h',pairFactor_fin_succ,sourceTop,Nat.cast_add,Nat.cast_one,
    ← mul_assoc]
  have ha : (r+1 : ℂ) * 2 ≠ 0 := by
    have : (r+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    exact mul_ne_zero this (by norm_num)
  rw [← mul_div_assoc,mul_div_mul_left _ _ ha]

end XuGap

#print axioms XuGap.erase_zero_product
#print axioms XuGap.markedWord_zero
#print axioms XuGap.pairFactor_fin_succ
#print axioms XuGap.markedTop_all
