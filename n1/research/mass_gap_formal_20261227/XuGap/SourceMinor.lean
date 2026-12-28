import XuGap.SourceTop

/-!
# Complementary Pfaffians of coordinate insertions

A term can survive only when its permutation fixes every selected
source slot. Apply the sign homomorphism to the induced permutation
of the remaining slots. No inverse of the quadratic form is used.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {I K J : Type*}

def slotPerm (e : (K ⊕ J) ≃ I) (π : Perm K) (τ : Perm J) : Perm I :=
  e.permCongr (Perm.sumCongr π τ)

theorem slotPerm_inl (e : (K ⊕ J) ≃ I) (π : Perm K) (τ : Perm J) (k : K) :
    slotPerm e π τ (e (Sum.inl k)) = e (Sum.inl (π k)) := by
  rw [slotPerm, permCongr_apply, e.symm_apply_apply]
  rfl

theorem slotPerm_inr (e : (K ⊕ J) ≃ I) (π : Perm K) (τ : Perm J) (j : J) :
    slotPerm e π τ (e (Sum.inr j)) = e (Sum.inr (τ j)) := by
  rw [slotPerm, permCongr_apply, e.symm_apply_apply]
  rfl

theorem slotPerm_injective (e : (K ⊕ J) ≃ I) (π : Perm K) :
    Function.Injective (slotPerm e π) := by
  intro τ υ h
  apply Equiv.ext
  intro j
  have he := congrArg (fun g : Perm I => g (e (Sum.inr j))) h
  simp only [slotPerm_inr] at he
  exact Sum.inr.inj (e.injective he)

theorem slotPerm_complete [Fintype J] (e : (K ⊕ J) ≃ I) (σ : Perm I)
    (h : ∀ k, σ (e (Sum.inl k)) = e (Sum.inl k)) :
    ∃ τ, slotPerm e 1 τ = σ := by
  have hi (j : J) : ∃ l, e (Sum.inr l) = σ (e (Sum.inr j)) := by
    obtain ⟨k|l,hh⟩ := e.surjective (σ (e (Sum.inr j)))
    · have hu := σ.injective ((h k).trans hh)
      cases e.injective hu
    · exact ⟨l, hh⟩
  choose f hf using hi
  have hinj : Function.Injective f := by
    intro a b hab
    have he : σ (e (Sum.inr a)) = σ (e (Sum.inr b)) := by
      rw [← hf, ← hf, hab]
    exact Sum.inr.inj (e.injective (σ.injective he))
  refine ⟨Equiv.ofBijective f hinj.bijective_of_finite, ?_⟩
  apply Equiv.ext
  intro x
  obtain ⟨k|j, rfl⟩ := e.surjective x
  · rw [slotPerm_inl]
    exact (h k).symm
  · rw [slotPerm_inr]
    exact hf j

theorem slotPerm_weight [Fintype I] [Fintype K] [Fintype J]
    [DecidableEq I] [DecidableEq K] [DecidableEq J]
    (e : (K ⊕ J) ≃ I) (π : Perm K) (τ : Perm J) :
    permutationWeight (slotPerm e π τ) = permutationWeight π * permutationWeight τ := by
  simp only [permutationWeight, slotPerm, Perm.sign_permCongr, Perm.sign_sumCongr,
    Units.val_mul, Int.cast_mul]

variable {P : Type*} [Fintype K] [Fintype I] [Fintype P] [DecidableEq I]

def selectedRows (e : (K ⊕ Paired P) ≃ I) : Matrix K I ℂ :=
  (1 : CBlock I).submatrix (fun k => e (Sum.inl k)) id

def remainingBlock (e : (K ⊕ Paired P) ≃ I) (A : CBlock I) : CBlock (Paired P) :=
  A.submatrix (fun p => e (Sum.inr p)) (fun p => e (Sum.inr p))

omit [Fintype I] in
theorem selectedRows_fixed (e : (K ⊕ Paired P) ≃ I) (A : CBlock I) (σ : Perm I)
    (h : sourceWord e A (selectedRows e) σ ≠ 0) :
    ∀ k, σ (e (Sum.inl k)) = e (Sum.inl k) := by
  intro k
  have hn := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul h) k (Finset.mem_univ k)
  by_contra hh
  apply hn
  rw [selectedRows, submatrix_apply, id_eq, Matrix.one_apply, if_neg (Ne.symm hh)]

variable [DecidableEq K] [DecidableEq P]

theorem selectedRows_term (e : (K ⊕ Paired P) ≃ I) (A : CBlock I) (τ : Perm (Paired P)) :
    permutationWeight (slotPerm e 1 τ) * sourceWord e A (selectedRows e) (slotPerm e 1 τ) =
      permutationWeight τ * pairingWord (remainingBlock e A) τ := by
  rw [slotPerm_weight, show permutationWeight (1 : Perm K) = 1 by simp [permutationWeight],
    one_mul]
  have he (k : K) : selectedRows e k (e (Sum.inl k)) = 1 :=
    Matrix.one_apply_eq _
  simp only [sourceWord, linearWord, slotPerm_inl, slotPerm_inr, Perm.one_apply, he,
    Finset.prod_const_one, one_mul, pairingWord, remainingBlock, submatrix_apply]

theorem selectedRows_minor (e : (K ⊕ Paired P) ≃ I) (A : CBlock I) :
    sourceTop e A (selectedRows e) = orderedPf (remainingBlock e A) := by
  rw [sourceTop, orderedPf]
  congr 1
  symm
  apply Finset.sum_bij_ne_zero (fun τ _ _ => slotPerm e 1 τ)
  · exact fun _ _ _ => Finset.mem_univ _
  · exact fun _ _ _ _ _ _ h => slotPerm_injective e 1 h
  · intro σ _ hn
    obtain ⟨τ,rfl⟩ := slotPerm_complete e σ (selectedRows_fixed e A σ (right_ne_zero_of_mul hn))
    exact ⟨τ, Finset.mem_univ _, by rw [← selectedRows_term e A τ]; exact hn, rfl⟩
  · exact fun τ _ _ => (selectedRows_term e A τ).symm

end XuGap

#print axioms XuGap.slotPerm_inl
#print axioms XuGap.slotPerm_inr
#print axioms XuGap.slotPerm_injective
#print axioms XuGap.slotPerm_complete
#print axioms XuGap.slotPerm_weight
#print axioms XuGap.selectedRows_fixed
#print axioms XuGap.selectedRows_term
#print axioms XuGap.selectedRows_minor
