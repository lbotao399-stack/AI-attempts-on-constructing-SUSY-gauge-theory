import XuGap.SlotLinearity

/-!
# Counting free coordinates in a chosen subspace by the shear identity

The appendix of two rows is on the right. Only the occupied rows
must be supported on the chosen coordinates.
-/

noncomputable section
open Matrix
namespace XuGap

variable {N k : ℕ} {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

theorem slotWord_count (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I) (ha : Aᵀ = -A)
    (B : Matrix (Fin k) I ℂ) (d : J → I)
    (hd : ∀ j : Fin k, ∑ i, B j (d i) • (Pi.single (d i) 1 : I → ℂ) = B j) :
    (∑ i, slotWord o A (appendedRows B (Pi.single (d i) 1) (A (d i)))) =
      ((Fintype.card J:ℂ) - k) * slotWord o A B := by
  have he (i : J) :
      slotWord o A (appendedRows B (Pi.single (d i) 1) (A (d i))) =
        slotWord o A B -
        ∑ j, B j (d i) * inSlot o hn A B j (Pi.single (d i) 1) := by
    have h := slotWord_shear o hn A ha B (Pi.single (d i) 1) (Pi.single (d i) 1)
    simp only [single_one_vecMul,single_one_dotProduct,Pi.single_eq_same,mul_one,
      mulVec,dotProduct_single] at h
    exact h
  have ht (j : Fin k) :
      (∑ i, B j (d i) * inSlot o hn A B j (Pi.single (d i) 1)) = slotWord o A B := by
    have h := congrArg (inSlot o hn A B j) (hd j)
    simpa only [map_sum,map_smul,smul_eq_mul,inSlot_original] using h
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_comm (f := fun i j =>
    B j (d i) * inSlot o hn A B j (Pi.single (d i) 1))]
  simp only [ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sub_mul]

theorem slotWord_euler (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I) (ha : Aᵀ = -A)
    (B : Matrix (Fin k) I ℂ) :
    (∑ i, slotWord o A (appendedRows B (Pi.single i 1) (A i))) =
      ((N:ℂ) - k) * slotWord o A B := by
  have hd (j : Fin k) : ∑ i, B j i • (Pi.single i 1 : I → ℂ) = B j := by
    simpa only [Pi.basisFun_apply,Pi.basisFun_repr] using (Pi.basisFun ℂ I).sum_repr (B j)
  have h := slotWord_count o hn A ha B id hd
  rwa [(Fintype.card_congr o).trans (Fintype.card_fin _)] at h

end XuGap

#print axioms XuGap.slotWord_count
#print axioms XuGap.slotWord_euler
