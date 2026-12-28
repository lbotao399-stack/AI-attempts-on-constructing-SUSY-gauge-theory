import XuGap.AlternatingRows

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Determinant rule on a fixed ordered frame
-/

variable {N k : ℕ} [NeZero N] (A : Kernel N) (f : Rows N k)

theorem frame_det (d : Matrix (Fin k) (Fin k) ℂ) :
    orderedWord N k A (fun j => (fun i => d i j) ᵥ* Matrix.of f) =
      orderedWord N k A f * d.det := by
  let L := (Matrix.of f).vecMulLinear
  let B := (alternatingWord A k).compLinearMap L
  let e := Pi.basisFun ℂ (Fin k)
  let g := fun j i => d i j
  have h : (fun i => L (e i)) = f := by
    funext i
    simp only [L,e,Pi.basisFun_apply,Matrix.vecMulLinear_apply,Matrix.single_vecMul,one_smul]
    rfl
  have t : e.toMatrix g = d := by
    ext i j
    rw [Basis.toMatrix_apply]
    exact Pi.basisFun_repr ℂ _ _ _
  have he : B e = orderedWord N k A f := by
    change alternatingWord A k (fun i => L (e i)) = _
    rw [h,alternating_apply]
  change B g = _
  rw [AlternatingMap.eq_smul_basis_det e B,AlternatingMap.smul_apply,Basis.det_apply,t,he,
    smul_eq_mul]

#print axioms XuGap.OriginalMeasure.frame_det

end XuGap.OriginalMeasure
