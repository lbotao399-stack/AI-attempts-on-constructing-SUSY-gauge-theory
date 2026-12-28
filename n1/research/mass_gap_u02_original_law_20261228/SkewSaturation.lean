import XuGap.KernelReadout
import XuGap.SlotWord

/-!
# Parity, lower threshold and saturation for the original ordered sum
-/

noncomputable section
open Matrix Module
namespace XuGap

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem regularSkew_even (A : CBlock I) (ha : Aᵀ = -A) (h : A.det ≠ 0) :
    Even (Fintype.card I) := by
  rcases Nat.even_or_odd (Fintype.card I) with he|ho
  · exact he
  have ht := det_transpose A
  rw [ha,det_neg,ho.neg_one_pow,neg_one_mul] at ht
  exact False.elim (h ((mul_eq_zero.mp ((two_mul _).trans (neg_eq_iff_add_eq_zero.mp ht))).resolve_left
    (by norm_num : (2 : ℂ) ≠ 0)))

omit [DecidableEq I] in
theorem nullity_bound (A : CBlock I) :
    finrank ℂ (LinearMap.ker A.mulVecLin) ≤ Fintype.card I := by
  rw [← finrank_pi ℂ]
  exact Submodule.finrank_le _

theorem skew_nullity_even (A : CBlock I) (ha : Aᵀ = -A) (hi : Even (Fintype.card I)) :
    Even (finrank ℂ (LinearMap.ker A.mulVecLin)) := by
  let k := finrank ℂ (LinearMap.ker A.mulVecLin)
  have hk : k ≤ Fintype.card I := nullity_bound A
  obtain ⟨B,hb⟩ := kernelRead_exists (K := Fin k) A (Fintype.card_fin k).symm
  have hc : Fintype.card (Fin k) + Fintype.card (Fin (Fintype.card I-k)) = Fintype.card I := by
    rw [Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨D,hd⟩ := isKernelBasis_exists B (rowComplement_dim B (kernelRead_onto hb.2) hc)
  have he := regularSkew_even _ (restrictedForm_skew A ha D)
    ((regularOnRows_iff A hd).mp (kernelRead_regular ha hb))
  rw [Fintype.card_fin,Nat.even_iff] at he
  rw [Nat.even_iff] at hi ⊢
  change k % 2 = 0
  omega

variable {k N : ℕ}

theorem slotWord_nonzero_iff (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I)
    (ha : Aᵀ = -A) (B : Matrix (Fin k) I ℂ) :
    slotWord o A B ≠ 0 ↔ (k ≤ N ∧ (N-k)%2 = 0) ∧
      Function.Surjective B.mulVec ∧ regularOnRows A B := by
  by_cases h : k ≤ N ∧ (N-k)%2 = 0
  · have hr : k + ((N-k)/2)*2 = N := by omega
    rw [slotWord_top o hn A B hr,sourceTop_regular_iff _ A ha,and_iff_right h]
  simp [slotWord_missing o hn A B h,h]

theorem slotWord_minimal (o : I ≃ Fin N) (hn : 0 < N) (hi : Even N)
    (A : CBlock I) (ha : Aᵀ = -A) (B : Matrix (Fin k) I ℂ)
    (hk : finrank ℂ (LinearMap.ker A.mulVecLin) = k) :
    slotWord o A B ≠ 0 ↔ Function.Bijective (kernelRead A B) := by
  have hc : Fintype.card I = N := (Fintype.card_congr o).trans (Fintype.card_fin N)
  have he := skew_nullity_even A ha (hc.symm ▸ hi)
  have hb := nullity_bound A
  rw [hk,Nat.even_iff] at he
  rw [Nat.even_iff] at hi
  have h : k ≤ N ∧ (N-k)%2 = 0 := by omega
  rw [slotWord_nonzero_iff o hn A ha B,and_iff_right h,kernelRead_minimal ha B
    (hk.trans (Fintype.card_fin k).symm)]

theorem slotWord_nonzero_at_nullity (o : I ≃ Fin N) (hn : 0 < N) (hi : Even N)
    (A : CBlock I) (ha : Aᵀ = -A) (hk : finrank ℂ (LinearMap.ker A.mulVecLin) = k) :
    ∃ B : Matrix (Fin k) I ℂ, slotWord o A B ≠ 0 := by
  obtain ⟨B,hb⟩ := kernelRead_exists (K := Fin k) A (hk.trans (Fintype.card_fin k).symm)
  exact ⟨B,(slotWord_minimal o hn hi A ha B hk).mpr hb⟩

theorem slotWord_below_nullity (o : I ≃ Fin N) (hn : 0 < N)
    (A : CBlock I) (ha : Aᵀ = -A) (B : Matrix (Fin k) I ℂ)
    (hk : k < finrank ℂ (LinearMap.ker A.mulVecLin)) :
    slotWord o A B = 0 := by
  by_cases h : k ≤ N ∧ (N-k)%2 = 0
  · have hr : k + ((N-k)/2)*2 = N := by omega
    rw [slotWord_top o hn A B hr]
    exact sourceTop_unsaturated _ _ ha _ ((Fintype.card_fin k).trans_lt hk)
  exact slotWord_missing _ hn _ _ h

end XuGap

#print axioms XuGap.regularSkew_even
#print axioms XuGap.nullity_bound
#print axioms XuGap.skew_nullity_even
#print axioms XuGap.slotWord_nonzero_iff
#print axioms XuGap.slotWord_minimal
#print axioms XuGap.slotWord_nonzero_at_nullity
#print axioms XuGap.slotWord_below_nullity
