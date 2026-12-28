import XuGap.PairTranspose

/-!
# Exact variation for any linear change of the Majorana coordinates

Sum the computed shear variation over the columns, with the same
ordered orientation at every degree. This avoids determinant division.
-/

noncomputable section
open Matrix
namespace XuGap

variable {N k : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

def slotVariation (o : I ≃ Fin N) (A : CBlock I) (B : Matrix (Fin k) I ℂ) (T : CBlock I) : ℂ :=
  ∑ j, slotWord o A (B.updateRow j ((B*T) j))

theorem slotPair_columns (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I)
    (B : Matrix (Fin k) I ℂ) (T : CBlock I) :
    slotPair o A B (Tᵀ * A) =
      ∑ i, slotWord o A (appendedRows B (Pi.single i 1) (Tᵀ i ᵥ* A)) := by
  rw [slotPair]
  apply Finset.sum_congr rfl
  intro i _
  exact appendedRows_expand o hn A B _ (Tᵀ i ᵥ* A)

theorem slotVariation_columns (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I)
    (B : Matrix (Fin k) I ℂ) (T : CBlock I) :
    (∑ i, ∑ j, (B *ᵥ Tᵀ i) j * slotWord o A (B.updateRow j (Pi.single i 1))) =
      slotVariation o A B T := by
  rw [Finset.sum_comm,slotVariation]
  apply Finset.sum_congr rfl
  intro j _
  exact inSlot_basis (inSlot o hn A B j) ((B*T) j)

theorem slotPair_ward (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I) (ha : Aᵀ = -A)
    (B : Matrix (Fin k) I ℂ) (T : CBlock I) :
    slotVariation o A B T + (1/2:ℂ) * slotPair o A B (Tᵀ * A + A * T) =
      T.trace * slotWord o A B := by
  have he : Tᵀ * A + A * T = Tᵀ * A - (Tᵀ * A)ᵀ := by
    rw [transpose_mul,transpose_transpose,ha,neg_mul,sub_neg_eq_add]
  rw [he,slotPair_sub,slotPair_transpose o hn,slotPair_columns o hn]
  simp_rw [slotWord_shear o hn A ha B,single_dotProduct,one_mul,transpose_apply]
  rw [Finset.sum_sub_distrib,slotVariation_columns o hn,← Finset.mul_sum]
  simp only [trace,diag_apply]
  ring

theorem slotVariation_preserved (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I) (ha : Aᵀ = -A)
    (B : Matrix (Fin k) I ℂ) (T : CBlock I) (ht : Tᵀ * A + A * T = 0) :
    slotVariation o A B T = T.trace * slotWord o A B := by
  have hz : slotPair o A B 0 = 0 := by simp [slotPair]
  simpa only [ht,hz,mul_zero,add_zero] using slotPair_ward o hn A ha B T

end XuGap

#print axioms XuGap.slotPair_columns
#print axioms XuGap.slotVariation_columns
#print axioms XuGap.slotPair_ward
#print axioms XuGap.slotVariation_preserved
