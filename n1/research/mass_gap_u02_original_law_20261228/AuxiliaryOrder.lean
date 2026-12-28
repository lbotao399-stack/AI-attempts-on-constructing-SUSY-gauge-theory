import XuGap.AuxiliarySlots

/-!
# Exact normalization on the ordered first-copy basis

Saturate the first copy completely. The remaining slots are exactly
the original order on the auxiliary copy, with no exchange sign.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {N m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

def canonicalRows (o : I ≃ Fin N) : Matrix (Fin N) I ℂ :=
  Matrix.of ((Pi.basisFun ℂ I).reindex o)

theorem canonicalRows_apply (o : I ≃ Fin N) (i : Fin N) :
    canonicalRows o i = Pi.single (o.symm i) 1 := by
  change ((Pi.basisFun ℂ I).reindex o) i = _
  rw [Basis.reindex_apply,Pi.basisFun_apply]

omit [Fintype I] [DecidableEq I] in
def pairedTail (o : I ≃ Fin N) (h : m*2 = N) : Paired (Fin m) ≃ I :=
  (finProdFinEquiv.trans (finCongr h)).trans o.symm

omit [Fintype I] [DecidableEq I] in
theorem jointOrder_head (o : I ≃ Fin N) (h : N + m*2 = N+N) (i : Fin N) :
    (jointOrder o).symm (wordSlots h (Sum.inl i)) = Sum.inl (o.symm i) := by
  apply (jointOrder o).injective
  rw [Equiv.apply_symm_apply,jointOrder,trans_apply,sumCongr_apply,Sum.map_inl,apply_symm_apply]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem jointOrder_tail (o : I ≃ Fin N) (h : m*2 = N) (p : Paired (Fin m)) :
    (jointOrder o).symm (wordSlots (congrArg (N+·) h) (Sum.inr p)) =
      Sum.inr (pairedTail o h p) := by
  apply (jointOrder o).injective
  rw [Equiv.apply_symm_apply,jointOrder,trans_apply,sumCongr_apply,Sum.map_inr,
    pairedTail,trans_apply,apply_symm_apply]
  rfl

theorem canonicalRows_select (o : I ≃ Fin N) :
    canonicalRows o = selectedRows ((wordSlots (k := N) (r := 0) (by simp)).trans o.symm) := by
  ext i j
  rw [canonicalRows_apply,Pi.single_apply,selectedRows,submatrix_apply,Matrix.one_apply]
  simp only [trans_apply,id_eq]
  have h : wordSlots (k := N) (r := 0) (N := N) (by simp) (Sum.inl i) = i := rfl
  simp only [h,eq_comm]

theorem canonicalRows_joint (o : I ≃ Fin N) (h : m*2 = N) :
    jointRows (canonicalRows o) 0 =
      selectedRows ((wordSlots (congrArg (N+·) h)).trans (jointOrder o).symm) := by
  ext i j
  rw [firstRow_apply,canonicalRows_apply,firstRow_single,Pi.single_apply,
    selectedRows,submatrix_apply,Matrix.one_apply,trans_apply,jointOrder_head,id_eq]
  simp only [eq_comm]

theorem canonicalRows_unit (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I) :
    slotWord o A (canonicalRows o) = 1 := by
  rw [slotWord_top o hn _ _ (r := 0) (by simp),canonicalRows_select,selectedRows_minor]
  simp [orderedPf,berezinTop,pairingWord,pairFactor,permutationWeight]

theorem jointWord_basis (o : I ≃ Fin N) (hn : 0 < N) (h : m*2 = N) (A E : CBlock I) :
    jointWord o A E (canonicalRows o) 0 = orderedPf (E.submatrix (pairedTail o h) (pairedTail o h)) := by
  rw [jointWord,slotWord_top (jointOrder o) (by omega) _ _ (congrArg (N+·) h),
    canonicalRows_joint o h,selectedRows_minor]
  apply congrArg orderedPf
  ext p q
  rw [remainingBlock,submatrix_apply,trans_apply,trans_apply,jointOrder_tail,jointOrder_tail]
  rfl

end XuGap

#print axioms XuGap.canonicalRows_apply
#print axioms XuGap.jointOrder_head
#print axioms XuGap.jointOrder_tail
#print axioms XuGap.canonicalRows_select
#print axioms XuGap.canonicalRows_joint
#print axioms XuGap.canonicalRows_unit
#print axioms XuGap.jointWord_basis
