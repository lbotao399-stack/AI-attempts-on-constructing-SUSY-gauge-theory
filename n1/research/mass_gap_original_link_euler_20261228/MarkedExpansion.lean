import XuGap.MovingSource

/-!
# The marked top coefficient on arbitrary ordered slots

An ordered mark contributes exactly half an appended pair after
antisymmetrization. This also accounts for every singular matrix.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {I : Type*} [Fintype I] [DecidableEq I] {N k r : ℕ}

theorem markedTop_reindex {J K P : Type*} [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype P] [DecidableEq P]
    (d : I ≃ J) (e : (K ⊕ Paired P) ≃ I) (A D : CBlock J)
    (B : Matrix K J ℂ) (p : P) :
    markedTop e (A.submatrix d d) (D.submatrix d d) (B.submatrix id d) p =
      markedTop (e.trans d) A D B p := by
  rw [markedTop,markedTop]
  congr 1
  apply Fintype.sum_equiv d.permCongr
  intro σ
  simp only [permutationWeight, Perm.sign_permCongr,markedWord,linearWord,pairMark,
    trans_apply,permCongr_apply,d.symm_apply_apply,submatrix_apply,id_eq]

theorem marked_over_slots (o : I ≃ Fin N) (hn : 0 < N)
    (h : k + (r+1)*2 = N) (A : CBlock I) (B : Matrix (Fin k) I ℂ)
    (u w : I → ℂ) :
    2 * (∑ p, markedTop ((wordSlots h).trans o.symm) A (vecMulVec u w) B p) =
      slotWord o A (appendedRows B u w) := by
  have h' : k+2+r*2 = N := by omega
  rw [Finset.mul_sum,slotWord_top o hn _ _ h',← sourceTop_reindex]
  simp_rw [← markedTop_exterior,← markedTop_reindex]
  have he : (exteriorPair u w).submatrix o.symm o.symm =
      exteriorPair (u ∘ o.symm) (w ∘ o.symm) := rfl
  rw [appendedRows_map]
  simp_rw [he]
  exact markedTop_all _ _ _ _ _ _

variable {K P : Type*} [Fintype K] [DecidableEq K] [Fintype P] [DecidableEq P]

omit [DecidableEq K] in
theorem markedTop_sum_linear (e : (K ⊕ Paired P) ≃ I) (A : CBlock I)
    (B : Matrix K I ℂ) (p : P) (D : CBlock I) :
    markedTop e A D B p =
      ∑ i, ∑ j, D i j * markedTop e A (vecMulVec (Pi.single i 1) (Pi.single j 1)) B p := by
  let w (i j : I) := markedWord e A (vecMulVec (Pi.single i 1) (Pi.single j 1)) B p
  have he : markedWord e A D B p = fun g => ∑ i, ∑ j, D i j * w i j g := by
    funext g
    simp [w,markedWord,pairMark,vecMulVec_apply,Pi.single_apply]
    exact mul_left_comm _ _ _
  unfold markedTop
  rw [he,berezinTop_sum (fun i g => ∑ j, D i j * w i j g),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [berezinTop_sum (fun j g => D i j * w i j g),Finset.sum_div]
  simp_rw [berezinTop_scale,mul_div_assoc]
  rfl

end XuGap

#print axioms XuGap.markedTop_reindex
#print axioms XuGap.marked_over_slots
#print axioms XuGap.markedTop_sum_linear
