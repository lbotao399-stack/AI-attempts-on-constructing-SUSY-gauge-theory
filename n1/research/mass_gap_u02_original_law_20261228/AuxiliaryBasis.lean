import XuGap.AuxiliaryOrder

/-!
# Calibration of the joint integral for arbitrary full first-copy tests

Every top form on the first copy alone is fixed by its value on
the canonical ordered basis. No auxiliary vacuum division is used.
-/

noncomputable section
open Matrix
namespace XuGap

variable {N m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

theorem firstCopy_calibration (o : I ≃ Fin N) (hn : 0 < N) (h : m*2 = N) (A E : CBlock I)
    (B : Matrix (Fin N) I ℂ) :
    jointWord o A E B 0 =
      orderedPf (E.submatrix (pairedTail o h) (pairedTail o h)) * slotWord o A B := by
  let e := (wordSlots (congrArg (N+·) h)).trans (jointOrder o).symm
  let f := (wordSlots (k := N) (r := 0) (N := N) (by simp)).trans o.symm
  let X := (alternatingSource e (jointForm A E)).compLinearMap firstRow
  let Y := alternatingSource f A
  have hx (D : Matrix (Fin N) I ℂ) : X D = jointWord o A E D 0 := by
    rw [jointWord,slotWord_top (jointOrder o) (by omega) _ _ (congrArg (N+·) h)]
    rfl
  have hy (D : Matrix (Fin N) I ℂ) : Y D = slotWord o A D := by
    rw [slotWord_top o hn _ _ (r := 0) (by simp)]
    rfl
  let b := (Pi.basisFun ℂ I).reindex o
  have hxb : X b = orderedPf (E.submatrix (pairedTail o h) (pairedTail o h)) :=
    (hx (canonicalRows o)).trans (jointWord_basis o hn h A E)
  have hyb : Y b = 1 := (hy (canonicalRows o)).trans (canonicalRows_unit o hn A)
  rw [← hx,← hy,X.eq_smul_basis_det b,Y.eq_smul_basis_det b,hxb,hyb,
    AlternatingMap.smul_apply,one_smul,smul_eq_mul]

theorem auxiliary_unit_ne (o : I ≃ Fin N) (h : m*2 = N) (E : CBlock I)
    (he : Eᵀ = -E) (hd : E.det ≠ 0) :
    orderedPf (E.submatrix (pairedTail o h) (pairedTail o h)) ≠ 0 := by
  rw [orderedPf_ne_zero _ (by rw [transpose_submatrix,he]; rfl),
    det_submatrix_equiv_self]
  exact hd

end XuGap

#print axioms XuGap.firstCopy_calibration
#print axioms XuGap.auxiliary_unit_ne
