import XuGap.MarkedExpansion

/-!
# Positive-exponent derivative with arbitrary matrix and row tangents

Every valid complement, including the empty one, has the same
one-half factor. Invalid degrees on either side vanish.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {I : Type*} [Fintype I] [DecidableEq I] {N k r : ℕ}

theorem marked_sum_pair (o : I ≃ Fin N) (hn : 0 < N) (h : k + r*2 = N)
    (A D : CBlock I) (B : Matrix (Fin k) I ℂ) :
    (∑ p, markedTop ((wordSlots h).trans o.symm) A D B p) =
      (1/2:ℂ) * slotPair o A B D := by
  cases r with
  | zero =>
    have hx : ¬(k+2 ≤ N ∧ (N-(k+2))%2 = 0) := by omega
    simp only [slotPair,slotWord_missing o hn _ _ hx,Fintype.sum_empty,
      Finset.sum_const_zero,mul_zero]
  | succ r =>
    let e := (wordSlots h).trans o.symm
    have he : (∑ p, markedTop e A D B p) =
        ∑ i, ∑ j, D i j *
          ∑ p, markedTop e A (vecMulVec (Pi.single i 1) (Pi.single j 1)) B p := by
      simp_rw [markedTop_sum_linear e A B _ D,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [he,slotPair,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← marked_over_slots o hn h]
    unfold e
    ring

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {B : 𝕜 → Matrix (Fin k) I ℂ} {V : Matrix (Fin k) I ℂ}
    {A : 𝕜 → CBlock I} {D : CBlock I} {t : 𝕜}

theorem moving_slot (o : I ≃ Fin N) (hn : 0 < N)
    (ha : ∀ i j, HasDerivAt (fun z => A z i j) (D i j) t)
    (hb : ∀ i j, HasDerivAt (fun z => B z i j) (V i j) t) :
    HasDerivAt (fun z => slotWord o (A z) (B z))
      ((∑ j, slotWord o (A t) ((B t).updateRow j (V j))) +
        (1/2:ℂ) * slotPair o (A t) (B t) D) t := by
  by_cases he : k ≤ N ∧ (N-k)%2 = 0
  · have hr : k + ((N-k)/2)*2 = N := by omega
    rw [← marked_sum_pair o hn hr]
    simp_rw [slotWord_top o hn _ _ hr]
    exact moving_top _ ha hb
  have hx : ¬(k+2 ≤ N ∧ (N-(k+2))%2 = 0) := by omega
  simp only [slotPair,slotWord_missing o hn _ _ he,slotWord_missing o hn _ _ hx,
    Finset.sum_const_zero,mul_zero,add_zero]
  exact hasDerivAt_const _ _

end XuGap

#print axioms XuGap.marked_sum_pair
#print axioms XuGap.moving_slot
