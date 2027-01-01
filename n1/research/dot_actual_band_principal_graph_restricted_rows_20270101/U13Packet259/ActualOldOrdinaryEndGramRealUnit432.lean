import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.Complex.Order
/-! Original real physical two-space Gram. If actual P,C are
selfadjoint idempotent (C=1−H), and actual restricted AF,AG
sum is surjective, then B=[AF P,AG C] has a right inverse
and the original Gram B B† is positive definite. No assertion
that totalized complex inverse is regular outside real slice. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 1000000

variable {I J K:Type*}[Fintype I][Fintype J][Fintype K]
  [DecidableEq I][DecidableEq J][DecidableEq K]

theorem actualOldOrdinaryEndGramRealUnit432
    (P:Matrix I I ℂ)(C:Matrix J J ℂ)(F:Matrix K I ℂ)(G:Matrix K J ℂ)
    (hP:P*P=P)(hC:C*C=C)(hPH:Pᴴ=P)(hCH:Cᴴ=C)
    (hSurj:∀x:K→ℂ,∃(u:I→ℂ)(v:J→ℂ),
      P *ᵥ u=u ∧ C *ᵥ v=v ∧ F *ᵥ u+G *ᵥ v=x):
    (F*P*Fᴴ+G*C*Gᴴ).PosDef ∧ IsUnit (F*P*Fᴴ+G*C*Gᴴ).det:=by
  let B:=Matrix.fromCols (F*P) (G*C)
  have hs:Function.Surjective B.mulVec:=by
    intro x
    obtain ⟨u,v,hu,hv,hx⟩:=hSurj x
    refine ⟨Sum.elim u v,?_⟩
    change Matrix.fromCols (F*P) (G*C) *ᵥ Sum.elim u v=x
    rw [Matrix.fromCols_mulVec_sumElim,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hu,hv]
    exact hx
  obtain ⟨D,hD⟩:=Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  have hi:Function.Injective B.vecMul:=by
    intro x y h
    have hxy:=congrArg (fun z=>z ᵥ* D) h
    simpa only [Matrix.vecMul_vecMul,hD,Matrix.vecMul_one] using hxy
  have hp:(B*Bᴴ).PosDef:=by
    have h:((1:Matrix (I⊕J) (I⊕J) ℂ)).PosDef:=Matrix.PosDef.one
    simpa using h.mul_mul_conjTranspose_same (B:=B) hi
  have he:B*Bᴴ=F*P*Fᴴ+G*C*Gᴴ:=by
    dsimp [B]
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromCols_mul_fromRows]
    simp only [Matrix.conjTranspose_mul,hPH,hCH]
    simp only [←Matrix.mul_assoc]
    rw [Matrix.mul_assoc F P P,hP,Matrix.mul_assoc G C C,hC]
  rw [he] at hp
  exact ⟨hp,(Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryEndGramRealUnit432
