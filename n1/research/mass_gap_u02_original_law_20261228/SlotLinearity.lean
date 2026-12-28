import XuGap.SlotWord

/-!
# The linear functional at any single slot and the final ordered pair
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {N k : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

def inSlot (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I)
    (B : Matrix (Fin k) I ℂ) (j : Fin k) : (I → ℂ) →ₗ[ℂ] ℂ where
  toFun v := slotWord o A (B.updateRow j v)
  map_add' v w := by
    by_cases h : k ≤ N ∧ (N-k)%2 = 0
    · have hr : k + ((N-k)/2)*2 = N := by omega
      simp only [slotWord_top o hn _ _ hr]
      exact sourceTop_add_row _ _ _ j v w
    simp [slotWord_missing o hn _ _ h]
  map_smul' z v := by
    by_cases h : k ≤ N ∧ (N-k)%2 = 0
    · have hr : k + ((N-k)/2)*2 = N := by omega
      simp only [slotWord_top o hn _ _ hr]
      exact sourceTop_smul_row _ _ _ j z v
    simp [slotWord_missing o hn _ _ h]

theorem inSlot_original (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I)
    (B : Matrix (Fin k) I ℂ) (j : Fin k) : inSlot o hn A B j (B j) = slotWord o A B := by
  change slotWord o A (B.updateRow j (B j)) = _
  rw [updateRow_eq_self]

theorem inSlot_basis (L : (I → ℂ) →ₗ[ℂ] ℂ) (u : I → ℂ) :
    (∑ i, u i * L (Pi.single i 1)) = L u := by
  have h := (Pi.basisFun ℂ I).sum_repr u
  simpa only [map_sum,map_smul,Pi.basisFun_apply,Pi.basisFun_repr,smul_eq_mul]
    using congrArg L h

omit [Fintype I] [DecidableEq I] in
theorem appendedRows_update (B : Matrix (Fin k) I ℂ) (u v w : I → ℂ) :
    (appendedRows B u v).updateRow (Fin.natAdd k (1:Fin 2)) w = appendedRows B u w := by
  ext i j
  refine Fin.addCases (m := k) (n := 2) ?_ ?_ i
  · intro a
    have h : a.castAdd 2 ≠ Fin.natAdd k (1:Fin 2) := by
      intro he
      have ht := congrArg Fin.val he
      simp at ht
      omega
    rw [updateRow_apply,if_neg h]
    simp only [appendedRows,Fin.append_left]
  intro a
  fin_cases a <;> simp [updateRow_apply,appendedRows]

theorem appendedRows_expand (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I)
    (B : Matrix (Fin k) I ℂ) (u v : I → ℂ) :
    (∑ j, v j * slotWord o A (appendedRows B u (Pi.single j 1))) =
      slotWord o A (appendedRows B u v) := by
  have h := inSlot_basis (inSlot o hn A (appendedRows B u v) (Fin.natAdd k (1:Fin 2))) v
  simp only [inSlot,LinearMap.coe_mk,AddHom.coe_mk,appendedRows_update] at h
  exact h

end XuGap

#print axioms XuGap.inSlot_original
#print axioms XuGap.inSlot_basis
#print axioms XuGap.appendedRows_update
#print axioms XuGap.appendedRows_expand
