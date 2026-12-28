import XuGap.ActualFiniteBerezinU01
import XuGap.SourceOrder

/-!
# Exact slot decomposition of the original ordered word

This representation also permits odd-dimensional complements in
intermediate algebra. Only the displayed degree equality is used.
-/

noncomputable section
open Matrix Equiv
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {N k r : ℕ}

def wordSlots (h : k + r*2 = N) : (Fin k ⊕ Paired (Fin r)) ≃ Fin N :=
  ((sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv).trans (finCongr h)

theorem wordSlots_row (h : k + r*2 = N) (i : Fin k) :
    (wordSlots h (Sum.inl i)).val = i.val := rfl

theorem wordSlots_pair (h : k + r*2 = N) (p : Fin r) (a : Fin 2) :
    (wordSlots h (Sum.inr (p,a))).val = k + 2*p.val + a.val := by
  change k + (a.val + 2*p.val) = _
  omega

theorem wordSlots_top (hn : 0 < N) (h : k + r*2 = N)
    (A : CBlock (Fin N)) (B : Matrix (Fin k) (Fin N) ℂ) :
    orderedWord N k A B = sourceTop (wordSlots h) A B := by
  rw [orderedWord,dif_neg hn.ne',if_pos (show k ≤ N ∧ (N-k)%2 = 0 by omega)]
  have hr : (N-k)/2 = r := by omega
  subst r
  simp only [sourceTop,pairFactor,Fintype.card_fin,berezinTop]
  refine congrArg (fun z : ℂ => z / _) ?_
  apply Finset.sum_congr rfl
  intro π _
  rw [sourceWord,linearWord,pairingWord,permutationWeight,mul_assoc]
  congr 2
  · apply Finset.prod_congr rfl
    intro j _
    have hj : (⟨j.val % N,Nat.mod_lt _ hn⟩ : Fin N) = wordSlots h (.inl j) :=
      Fin.ext ((Nat.mod_eq_of_lt (by omega)).trans (wordSlots_row h j).symm)
    rw [hj]
  · apply Finset.prod_congr rfl
    intro j _
    have hj (a : Fin 2) : (⟨(k+2*j.val+a.val) % N,Nat.mod_lt _ hn⟩ : Fin N) =
        wordSlots h (.inr (j,a)) :=
      Fin.ext ((Nat.mod_eq_of_lt (by omega)).trans (wordSlots_pair h j a).symm)
    have hz := hj 0
    have ho := hj 1
    simp only [Fin.val_zero,Fin.val_one,add_zero] at hz ho
    rw [hz,ho]

end XuGap

#print axioms XuGap.wordSlots_row
#print axioms XuGap.wordSlots_pair
#print axioms XuGap.wordSlots_top
