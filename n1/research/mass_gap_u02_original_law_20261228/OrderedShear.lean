import XuGap.MarkedSlots

/-!
# All-degree finite Grassmann Schwinger–Dyson identity

The exponent is positive and the two new rows occur at the right.
Row j in the contact term is replaced in place. No sign has been
dropped by moving an occupied row past another one.
-/

noncomputable section
open Matrix Equiv
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {N k : ℕ}

theorem orderedWord_missing (hn : 0 < N) (h : ¬ (k ≤ N ∧ (N-k)%2 = 0))
    (A : CBlock (Fin N)) (B : Matrix (Fin k) (Fin N) ℂ) : orderedWord N k A B = 0 := by
  rw [orderedWord,dif_neg hn.ne',if_neg h]

theorem orderedWord_shear (hn : 0 < N) (A : CBlock (Fin N)) (ha : Aᵀ = -A)
    (B : Matrix (Fin k) (Fin N) ℂ) (u v : Fin N → ℂ) :
    orderedWord N (k+2) A (appendedRows B u (v ᵥ* A)) =
      orderedWord N k A B * (u ⬝ᵥ v) -
        ∑ j, (B *ᵥ v) j * orderedWord N k A (B.updateRow j u) := by
  by_cases h : k ≤ N ∧ (N-k)%2 = 0
  · obtain ⟨r,hr⟩ : ∃ r, k + r*2 = N := ⟨(N-k)/2,by omega⟩
    have he := sourceTop_shear_identity (wordSlots hr) A ha B v u
    simp_rw [← wordSlots_top hn hr] at he
    rw [← he]
    cases r with
    | zero =>
      rw [orderedWord_missing hn (by omega)]
      simp
    | succ r =>
      have ht : k+2 + r*2 = N := by omega
      rw [wordSlots_top hn ht,markedTop_all hr ht]
  · have h' : ¬(k+2 ≤ N ∧ (N-(k+2))%2 = 0) := by omega
    simp only [orderedWord_missing hn h',orderedWord_missing hn h,zero_mul,mul_zero,
      Finset.sum_const_zero,sub_zero]

theorem orderedWord_permutation (hn : 0 < N) (A : CBlock (Fin N))
    (B : Matrix (Fin k) (Fin N) ℂ) (π : Perm (Fin k)) :
    orderedWord N k A (B.submatrix π id) = permutationWeight π * orderedWord N k A B := by
  by_cases h : k ≤ N ∧ (N-k)%2 = 0
  · have hr : k + ((N-k)/2)*2 = N := by omega
    rw [wordSlots_top hn hr,wordSlots_top hn hr,sourceTop_permute]
  · rw [orderedWord_missing hn h,orderedWord_missing hn h,mul_zero]

theorem orderedWord_repeat (hn : 0 < N) (A : CBlock (Fin N))
    (B : Matrix (Fin k) (Fin N) ℂ) {i j : Fin k} (hne : i ≠ j) (he : B i = B j) :
    orderedWord N k A B = 0 := by
  by_cases h : k ≤ N ∧ (N-k)%2 = 0
  · have hr : k + ((N-k)/2)*2 = N := by omega
    rw [wordSlots_top hn hr,sourceTop_repeat _ _ _ hne he]
  · exact orderedWord_missing hn h _ _

end XuGap

#print axioms XuGap.orderedWord_missing
#print axioms XuGap.orderedWord_shear
#print axioms XuGap.orderedWord_permutation
#print axioms XuGap.orderedWord_repeat
