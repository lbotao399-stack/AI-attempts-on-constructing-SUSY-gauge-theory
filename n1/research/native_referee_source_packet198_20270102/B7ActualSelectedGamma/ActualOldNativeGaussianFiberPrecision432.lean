import OriginalActualFullIncidentNativeCombined432
import Mathlib.LinearAlgebra.Matrix.Block
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.MagneticGrid
open Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {I C:Type*}[Fintype I][DecidableEq I][Fintype C][DecidableEq C]
theorem actualUsedPrecisionFibers (p:I→C)(Cov:Matrix I I ℝ)(hCov:Cov.PosDef)
    (hcross:∀i j,p i≠p j→Cov i j=0):
    ∀i j,(Cov⁻¹) i j=
      if h:p i=p j then ((Cov.toSquareBlock p (p i))⁻¹)
        ⟨i,rfl⟩ ⟨j,h.symm⟩ else 0:=by
  classical
  let Fib:=fun c:C=>{i:I // p i=c}
  let e: (Σc,Fib c)≃I:=Equiv.sigmaFiberEquiv p
  let B:=fun c=>Cov.toSquareBlock p c
  have hB:∀c,(B c).PosDef:=fun c=>
    hCov.submatrix Subtype.val_injective
  have hdiag:Cov.submatrix e e=blockDiagonal' B:=by
    ext ⟨c,i⟩ ⟨d,j⟩
    by_cases h:c=d
    · subst d
      rw [Matrix.blockDiagonal'_apply_eq]
      rfl
    · rw [Matrix.blockDiagonal'_apply_ne B i j h]
      exact hcross i.1 j.1 (by simpa [i.2,j.2] using h)
  have hinv:(Cov.submatrix e e)⁻¹=blockDiagonal' (fun c=>(B c)⁻¹):=by
    apply Matrix.inv_eq_right_inv
    rw [hdiag,←Matrix.blockDiagonal'_mul]
    have he:(fun c=>B c*(B c)⁻¹)=(1:∀c,Matrix (Fib c) (Fib c) ℝ):=by
      funext c
      exact Matrix.mul_nonsing_inv _ (hB c).det_pos.ne'.isUnit
    rw [he,Matrix.blockDiagonal'_one]
  rw [Matrix.inv_submatrix_equiv] at hinv
  intro i j
  have h:=congrFun (congrFun hinv ⟨p i,⟨i,rfl⟩⟩) ⟨p j,⟨j,rfl⟩⟩
  change (Cov⁻¹) i j = (blockDiagonal' (fun c=>(B c)⁻¹))
    ⟨p i,⟨i,rfl⟩⟩ ⟨p j,⟨j,rfl⟩⟩ at h
  by_cases he:p i=p j
  · rw [dif_pos he]
    have heq : (⟨p j,⟨j,rfl⟩⟩ : Σc,Fib c)=⟨p i,⟨j,he.symm⟩⟩ := e.injective rfl
    rw [heq,Matrix.blockDiagonal'_apply_eq] at h
    exact h
  · rw [dif_neg he]
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ he] at h
    exact h


end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualUsedPrecisionFibers
