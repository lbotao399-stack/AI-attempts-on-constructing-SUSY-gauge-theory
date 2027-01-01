import XuGap.ActualU1AdjointAlgebraU01
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Actual physical color gauge on complete site/spin/color slots.
Full determinant and two-spin filled determinant are exactly one. -/
noncomputable section
namespace B7ActualOldPhysicalColorGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators

theorem ad_transpose_mul (u:SU2):(adMatrix u)ᵀ*adMatrix u=1:=by
  rw [show (adMatrix u)ᵀ=star (adMatrix u) by
    ext a b
    simp [adMatrix,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]]
  exact adjoint_unitaryL u

theorem ad_det_square (u:SU2):(adMatrix u).det^2=1:=by
  have h:=congrArg Matrix.det (ad_transpose_mul u)
  simpa [Matrix.det_mul,Matrix.det_transpose,pow_two] using h

def slotReindex (n k:ℕ):Fin 3×(Site n×Fin k)≃Site n×Fin k×Fin 3 where
  toFun x:=(x.2.1,x.2.2,x.1)
  invFun x:=(x.2.2,x.1,x.2.1)
  left_inv x:=by rcases x with ⟨a,x,s⟩;rfl
  right_inv x:=by rcases x with ⟨x,s,a⟩;rfl

def groupMatrix (n k:ℕ)(g:Site n→SU2):Matrix (Site n×Fin k×Fin 3) (Site n×Fin k×Fin 3) ℂ:=
  Matrix.reindex (slotReindex n k) (slotReindex n k)
    (Matrix.blockDiagonal (fun x:Site n×Fin k=>adMatrix (g x.1)))

theorem groupMatrix_apply (n k:ℕ)(g:Site n→SU2)(i j:Site n×Fin k×Fin 3):
    groupMatrix n k g i j =
      if i.1=j.1 ∧ i.2.1=j.2.1 then adMatrix (g i.1) i.2.2 j.2.2 else 0:=by
  simp [groupMatrix,Matrix.reindex_apply,Matrix.blockDiagonal_apply,slotReindex,Prod.mk.injEq]

theorem groupMatrix_det (n k:ℕ)(g:Site n→SU2):
    (groupMatrix n k g).det=∏x:Site n,(adMatrix (g x)).det^k:=by
  rw [groupMatrix,Matrix.det_reindex_self,Matrix.det_blockDiagonal,Fintype.prod_prod_type]
  simp

theorem full_det_one (n:ℕ)(g:Site n→SU2):(groupMatrix n 4 g).det=1:=by
  rw [groupMatrix_det]
  apply Finset.prod_eq_one
  intro x hx
  rw [show (4:ℕ)=2*2 by decide,pow_mul,ad_det_square,one_pow]

theorem filled_two_spin_det_one (n:ℕ)(g:Site n→SU2):(groupMatrix n 2 g).det=1:=by
  rw [groupMatrix_det]
  simp [ad_det_square]

end B7ActualOldPhysicalColorGauge
#print axioms B7ActualOldPhysicalColorGauge.full_det_one
#print axioms B7ActualOldPhysicalColorGauge.filled_two_spin_det_one
