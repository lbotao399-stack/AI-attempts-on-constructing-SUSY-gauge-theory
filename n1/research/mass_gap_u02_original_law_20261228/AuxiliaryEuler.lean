import XuGap.SlotEuler
import XuGap.AuxiliarySlots

/-!
# Identical first-copy recurrence before and after adjoining the auxiliary variables
-/

noncomputable section
open Matrix
namespace XuGap

variable {N k : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

theorem jointRows_span (B : Matrix (Fin k) I ℂ) (j : Fin k) :
    ∑ i : I, jointRows B 0 j (Sum.inl i) •
      (Pi.single (Sum.inl i) 1 : I ⊕ I → ℂ) = jointRows B 0 j := by
  have h := congrArg firstRow ((Pi.basisFun ℂ I).sum_repr (B j))
  simp only [map_sum,map_smul,Pi.basisFun_apply,Pi.basisFun_repr,firstRow_single] at h
  exact h

theorem jointWord_euler (o : I ≃ Fin N) (hn : 0 < N) (A E : CBlock I)
    (ha : Aᵀ = -A) (he : Eᵀ = -E) (B : Matrix (Fin k) I ℂ) :
    (∑ i, jointWord o A E (appendedRows B (Pi.single i 1) (A i)) 0) =
    ((N:ℂ) - k) * jointWord o A E B 0 := by
  have h := slotWord_count (jointOrder o) (by omega) _ (jointForm_skew ha he)
    (jointRows B 0) Sum.inl (jointRows_span B)
  simp only [jointWord,jointRows_append,firstRow_single,firstRow_form A E]
  rwa [(Fintype.card_congr o).trans (Fintype.card_fin _)] at h

omit [DecidableEq I] in
theorem jointRows_range (B : Matrix (Fin k) I ℂ) (v : I ⊕ I → ℂ) :
    jointRows B 0 *ᵥ v = B *ᵥ (v ∘ Sum.inl) := by
  ext j
  simp [mulVec,dotProduct,Fintype.sum_sum_type,jointRows]

theorem jointWord_excess (o : I ≃ Fin N) (hn : 0 < N) (A E : CBlock I)
    (ha : Aᵀ = -A) (he : Eᵀ = -E) (B : Matrix (Fin k) I ℂ)
    (hk : N < k) : jointWord o A E B 0 = 0 := by
  by_contra h
  have hr := ((slotWord_nonzero_iff (jointOrder o) (by omega) _ (jointForm_skew ha he)
    (jointRows B 0)).mp h).2.1
  have hb : Function.Surjective B.mulVec := by
    intro y
    obtain ⟨v,hv⟩ := hr y
    exact ⟨v ∘ Sum.inl,(jointRows_range B v).symm.trans hv⟩
  have ht := B.rank_le_card_width
  have htopp : LinearMap.range B.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hb
  rw [rank,htopp,finrank_top,Module.finrank_pi,Fintype.card_fin,
    Fintype.card_congr o,Fintype.card_fin] at ht
  exact not_le.mpr hk ht

end XuGap

#print axioms XuGap.jointRows_span
#print axioms XuGap.jointWord_euler
#print axioms XuGap.jointRows_range
#print axioms XuGap.jointWord_excess
