import XuGap.OrderedShear
import XuGap.SourceTransport
import XuGap.SourceCoordinates

/-!
# Ordered words on unflattened slots
-/

noncomputable section
open Matrix Equiv
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {N k r : ℕ} {I : Type*}

def slotWord (o : I ≃ Fin N) (A : CBlock I) (B : Matrix (Fin k) I ℂ) : ℂ :=
  orderedWord N k (A.submatrix o.symm o.symm) (B.submatrix id o.symm)

theorem slotWord_missing (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I)
    (B : Matrix (Fin k) I ℂ) (h : ¬ (k ≤ N ∧ (N-k)%2 = 0)) : slotWord o A B = 0 :=
  orderedWord_missing hn h _ _

theorem slotWord_permutation (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I)
    (B : Matrix (Fin k) I ℂ) (π : Perm (Fin k)) :
    slotWord o A (B.submatrix π id) = permutationWeight π * slotWord o A B :=
  orderedWord_permutation hn _ (B.submatrix id o.symm) π

theorem slotWord_repeat (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I)
    (B : Matrix (Fin k) I ℂ) {i j : Fin k} (h : i ≠ j) (he : B i = B j) :
    slotWord o A B = 0 :=
  orderedWord_repeat hn _ (B.submatrix id o.symm) h (congrArg (fun w => w ∘ o.symm) he)

theorem appendedRows_map {J : Type*} (B : Matrix (Fin k) I ℂ) (u w : I → ℂ)
    (d : J → I) :
    (appendedRows B u w).submatrix id d =
    appendedRows (B.submatrix id d) (u ∘ d) (w ∘ d) := by
  ext i j
  obtain ⟨a|a,rfl⟩ := (finSumFinEquiv (m := k) (n := 2)).surjective i
  · simp [submatrix_apply,appendedRows]
  · fin_cases a <;> simp [submatrix_apply,appendedRows]

theorem slotRow_update {J : Type*} (B : Matrix (Fin k) I ℂ) (u : I → ℂ)
    (d : J → I) (j : Fin k) :
    (B.updateRow j u).submatrix id d = (B.submatrix id d).updateRow j (u ∘ d) := by
  ext a b
  by_cases h : a = j <;> simp [submatrix_apply,h]

variable [Fintype I]

theorem slotWord_shear (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I) (ha : Aᵀ = -A)
    (B : Matrix (Fin k) I ℂ) (u v : I → ℂ) :
    slotWord o A (appendedRows B u (v ᵥ* A)) = slotWord o A B * (u ⬝ᵥ v) -
      ∑ j, (B *ᵥ v) j * slotWord o A (B.updateRow j u) := by
  have haa : (A.submatrix o.symm o.symm)ᵀ = -(A.submatrix o.symm o.symm) := by
    rw [transpose_submatrix,ha]
    rfl
  have h := orderedWord_shear hn _ haa (B.submatrix id o.symm) (u ∘ o.symm) (v ∘ o.symm)
  have he : (v ∘ o.symm) ∘ o.symm.symm = v := funext fun i => congrArg v (o.symm_apply_apply i)
  have hd : (u ∘ o.symm) ⬝ᵥ (v ∘ o.symm) = u ⬝ᵥ v :=
    Fintype.sum_equiv o.symm _ _ (fun _ => rfl)
  rw [submatrix_vecMul_equiv,submatrix_mulVec_equiv,he,hd] at h
  simpa only [slotWord,appendedRows_map,slotRow_update,Function.comp_id] using h

variable [DecidableEq I]

theorem slotWord_top (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I)
    (B : Matrix (Fin k) I ℂ) (h : k + r*2 = N) :
    slotWord o A B = sourceTop ((wordSlots h).trans o.symm) A B := by
  rw [slotWord,wordSlots_top hn h,sourceTop_reindex]

end XuGap

#print axioms XuGap.slotWord_missing
#print axioms XuGap.slotWord_permutation
#print axioms XuGap.slotWord_repeat
#print axioms XuGap.appendedRows_map
#print axioms XuGap.slotRow_update
#print axioms XuGap.slotWord_shear
#print axioms XuGap.slotWord_top
