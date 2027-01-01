import B7ActualOldPhysicalColorGaugeDet432
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Same exact actual physical gauge matrix is real orthogonal, not just
determinant one; this is the full color tensor before resolution. -/
noncomputable section
namespace B7ActualOldPhysicalColorGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix

theorem groupMatrix_star_transpose (n k:ℕ)(g:Site n→SU2):
    star (groupMatrix n k g)=(groupMatrix n k g)ᵀ:=by
  ext i j
  simp only [Matrix.star_apply,Matrix.transpose_apply,groupMatrix_apply]
  split <;> simp [adMatrix]

theorem groupMatrix_mul (n k:ℕ)(g h:Site n→SU2):
    groupMatrix n k (fun x=>g x*h x)=groupMatrix n k g*groupMatrix n k h:=by
  let e:=slotReindex n k
  change Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.blockDiagonal (fun x:Site n×Fin k=>adMatrix (g x.1*h x.1)))=
    Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.blockDiagonal (fun x:Site n×Fin k=>adMatrix (g x.1)))*
    Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.blockDiagonal (fun x:Site n×Fin k=>adMatrix (h x.1)))
  rw [←map_mul,←Matrix.blockDiagonal_mul]
  congr 2
  funext x
  exact adjoint_mul (g x.1) (h x.1)

theorem groupMatrix_one (n k:ℕ):
    groupMatrix n k (fun _=>1)=1:=by
  unfold groupMatrix
  simp only [adjoint_one]
  rw [show (fun _:Site n×Fin k => (1:Mat3)) = 1 from rfl,Matrix.blockDiagonal_one]
  ext i j
  simp [Matrix.reindex_apply,Matrix.one_apply]

theorem groupMatrix_inv_mul (n k:ℕ)(g:Site n→SU2):
    groupMatrix n k (fun x=>(g x)⁻¹)*groupMatrix n k g=1:=by
  rw [←groupMatrix_mul]
  simp only [inv_mul_cancel,groupMatrix_one]

theorem groupMatrix_mul_inv (n k:ℕ)(g:Site n→SU2):
    groupMatrix n k g*groupMatrix n k (fun x=>(g x)⁻¹)=1:=by
  rw [←groupMatrix_mul]
  simp only [mul_inv_cancel,groupMatrix_one]

theorem groupMatrix_inv_star (n k:ℕ)(g:Site n→SU2):
    groupMatrix n k (fun x=>(g x)⁻¹)=star (groupMatrix n k g):=by
  ext i j
  simp only [Matrix.star_apply,groupMatrix_apply,adjoint_inverse]
  by_cases hh:i.1=j.1 ∧ i.2.1=j.2.1
  · have hi:i.1=j.1:=hh.1
    have hj:j.1=i.1 ∧ j.2.1=i.2.1:=⟨hh.1.symm,hh.2.symm⟩
    simp only [if_pos hh,if_pos hj,Matrix.star_apply]; rw [hi]
  · have hj:¬(j.1=i.1 ∧ j.2.1=i.2.1):=fun h=>hh ⟨h.1.symm,h.2.symm⟩
    simp [hh,hj]

theorem groupMatrix_orthogonal (n k:ℕ)(g:Site n→SU2):
    (groupMatrix n k g)ᵀ*groupMatrix n k g=1:=by
  rw [←groupMatrix_star_transpose,←groupMatrix_inv_star,groupMatrix_inv_mul]

end B7ActualOldPhysicalColorGauge
#print axioms B7ActualOldPhysicalColorGauge.groupMatrix_orthogonal
