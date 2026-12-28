import XuGap.OrderedVariation

/-!
# Differential of the exact source polynomial with moving rows

The quadratic form is held fixed. Each source contributes one
ordered derivative, including at zero and overfull degree.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {I K P : Type*} [Fintype K] [DecidableEq K]
    {B : ℂ → Matrix K I ℂ} {D : Matrix K I ℂ} {t : ℂ}

theorem rows_derivative (h : ∀ i j, HasDerivAt (fun z => B z i j) (D i j) t)
    (g : K → I) :
    HasDerivAt (fun z => linearWord (B z) g)
      (∑ i, linearWord ((B t).updateRow i (D i)) g) t := by
  simpa only [linearWord_update,smul_eq_mul,mul_comm] using
    (HasDerivAt.finset_prod (u := Finset.univ) (f := fun i z => B z i (g i))
      (f' := fun i => D i (g i)) (fun i _ => h i _))

variable [Fintype I] [DecidableEq I] [Fintype P]

theorem sourceTop_rows_derivative (e : (K ⊕ Paired P) ≃ I) (A : CBlock I)
    (h : ∀ i j, HasDerivAt (fun z => B z i j) (D i j) t) :
    HasDerivAt (fun z => sourceTop e A (B z))
      (∑ i, sourceTop e A ((B t).updateRow i (D i))) t := by
  let W (i : K) := sourceWord e A ((B t).updateRow i (D i))
  have he (g : I → I) : HasDerivAt (fun z => sourceWord e A (B z) g)
      (∑ i, W i g) t := by
    simpa only [W,sourceWord,Finset.sum_mul] using
      (rows_derivative h (fun j => g (e (.inl j)))).mul_const
        (pairingWord A (fun p => g (e (.inr p))))
  have hf := (HasDerivAt.sum (u := Finset.univ)
    (A := fun g : Perm I => fun z => permutationWeight g * sourceWord e A (B z) g)
    (fun g _ => (he g).const_mul (permutationWeight g))).div_const (pairFactor P)
  change HasDerivAt _ (berezinTop (fun g => ∑ i, W i g) / pairFactor P) t at hf
  rw [berezinTop_sum W,Finset.sum_div] at hf
  exact hf

variable {k N : ℕ}

theorem slotWord_rows_derivative (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I)
    {R : ℂ → Matrix (Fin k) I ℂ} {V : Matrix (Fin k) I ℂ}
    (h : ∀ i j, HasDerivAt (fun z => R z i j) (V i j) t) :
    HasDerivAt (fun z => slotWord o A (R z))
      (∑ i, slotWord o A ((R t).updateRow i (V i))) t := by
  by_cases he : k ≤ N ∧ (N-k)%2 = 0
  · have hr : k + ((N-k)/2)*2 = N := by omega
    simp_rw [slotWord_top o hn _ _ hr]
    exact sourceTop_rows_derivative _ _ h
  simp only [slotWord_missing o hn _ _ he,Finset.sum_const_zero]
  exact hasDerivAt_const _ _

end XuGap

#print axioms XuGap.rows_derivative
#print axioms XuGap.sourceTop_rows_derivative
#print axioms XuGap.slotWord_rows_derivative
