import XuGap.SlotLinearity

/-!
# Pair insertion and its transpose

An antisymmetric matrix contributes with the factor one half
from the positive Majorana exponent.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {N k : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

def endSwap (k : ℕ) : Perm (Fin (k+2)) :=
  Equiv.swap (Fin.natAdd k (0:Fin 2)) (Fin.natAdd k (1:Fin 2))

omit [Fintype I] [DecidableEq I] in
theorem endSwap_apply (B : Matrix (Fin k) I ℂ) (u v : I → ℂ) :
    (appendedRows B u v).submatrix (endSwap k) id = appendedRows B v u := by
  ext i j
  refine Fin.addCases (m := k) (n := 2) ?_ ?_ i
  · intro a
    have h (t : Fin 2) : a.castAdd 2 ≠ Fin.natAdd k t := by
      intro he
      have ht := congrArg Fin.val he
      simp at ht
      omega
    simp only [submatrix_apply,endSwap,swap_apply_of_ne_of_ne (h _) (h _),id_eq,
      appendedRows,Fin.append_left]
  intro a
  fin_cases a <;> simp [endSwap,appendedRows]

omit [Fintype I] [DecidableEq I] in
theorem slotWord_flip (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I)
    (B : Matrix (Fin k) I ℂ) (u v : I → ℂ) :
    slotWord o A (appendedRows B v u) = -slotWord o A (appendedRows B u v) := by
  have h : Fin.natAdd k (0:Fin 2) ≠ Fin.natAdd k (1:Fin 2) := by simp
  rw [← endSwap_apply,slotWord_permutation o hn,endSwap,permutationWeight,Perm.sign_swap h]
  simp

def slotPair (o : I ≃ Fin N) (A : CBlock I) (B : Matrix (Fin k) I ℂ) (R : CBlock I) : ℂ :=
  ∑ i, ∑ j, R i j * slotWord o A (appendedRows B (Pi.single i 1) (Pi.single j 1))

theorem slotPair_transpose (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I)
    (B : Matrix (Fin k) I ℂ) (R : CBlock I) :
    slotPair o A B Rᵀ = -slotPair o A B R := by
  rw [slotPair,Finset.sum_comm,slotPair]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [transpose_apply,slotWord_flip o hn A B (Pi.single i 1),mul_neg]

theorem slotPair_sub (o : I ≃ Fin N) (A : CBlock I)
    (B : Matrix (Fin k) I ℂ) (R S : CBlock I) :
    slotPair o A B (R-S) = slotPair o A B R - slotPair o A B S := by
  simp only [slotPair,sub_apply,sub_mul,Finset.sum_sub_distrib]

end XuGap

#print axioms XuGap.endSwap_apply
#print axioms XuGap.slotWord_flip
#print axioms XuGap.slotPair_transpose
#print axioms XuGap.slotPair_sub
