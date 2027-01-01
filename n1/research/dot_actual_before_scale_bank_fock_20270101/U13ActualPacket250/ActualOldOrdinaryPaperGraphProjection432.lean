import ActualOldOrdinaryPaperSpinGraphBlocks432
/-! Literal old 2P-1=gammaFive*((2f-1)I+2i sum(w gamma))
same Paper first2/last2 block, same actual f,w from variable
band below. On punctured graph w=f v and f(1+v.v)=1. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinaryPaperBandProjection432(f:ℂ)(w:Fin 4→ℂ):Matrix (Fin 4) (Fin 4) ℂ:=
  (1/2:ℂ) • ((1:Matrix (Fin 4) (Fin 4) ℂ)+
    actualOldOrdinaryPaperGammaFive432*((2*f-1) • (1:Matrix (Fin 4) (Fin 4) ℂ)+
      (2*I:ℂ) • actualOldOrdinaryPaperGBlock432 w))

theorem actualOldOrdinaryPaperBandPlusPlus432(f:ℂ)(w:Fin 4→ℂ):
    (actualOldOrdinaryPaperBandProjection432 f w).submatrix
      actualOldOrdinaryPlusSpin432 actualOldOrdinaryPlusSpin432=
      f • (1:Matrix (Fin 2) (Fin 2) ℂ):=by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [actualOldOrdinaryPaperBandProjection432,actualOldOrdinaryPaperGammaFive432,
      actualOldOrdinaryPaperGBlock432,actualOldOrdinaryPaperGamma432,
      actualOldOrdinaryPlusSpin432,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,Matrix.one_apply] <;> ring

theorem actualOldOrdinaryPaperBandMinusPlus432(f:ℂ)(w:Fin 4→ℂ):
    (actualOldOrdinaryPaperBandProjection432 f w).submatrix
      actualOldOrdinaryMinusSpin432 actualOldOrdinaryPlusSpin432=
      actualOldOrdinaryPaperGraphX432 w:=by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [actualOldOrdinaryPaperBandProjection432,actualOldOrdinaryPaperGammaFive432,
      actualOldOrdinaryPaperGBlock432,actualOldOrdinaryPaperGamma432,
      actualOldOrdinaryPaperGraphX432,actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,Matrix.one_apply] <;> ring

theorem actualOldOrdinaryPaperBandPlusMinus432(f:ℂ)(w:Fin 4→ℂ):
    (actualOldOrdinaryPaperBandProjection432 f w).submatrix
      actualOldOrdinaryPlusSpin432 actualOldOrdinaryMinusSpin432=
      actualOldOrdinaryPaperGraphY432 w:=by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [actualOldOrdinaryPaperBandProjection432,actualOldOrdinaryPaperGammaFive432,
      actualOldOrdinaryPaperGBlock432,actualOldOrdinaryPaperGamma432,
      actualOldOrdinaryPaperGraphY432,actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,Matrix.one_apply] <;> ring

theorem actualOldOrdinaryPaperBandMinusMinus432(f:ℂ)(w:Fin 4→ℂ):
    (actualOldOrdinaryPaperBandProjection432 f w).submatrix
      actualOldOrdinaryMinusSpin432 actualOldOrdinaryMinusSpin432=
      (1-f) • (1:Matrix (Fin 2) (Fin 2) ℂ):=by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [actualOldOrdinaryPaperBandProjection432,actualOldOrdinaryPaperGammaFive432,
      actualOldOrdinaryPaperGBlock432,actualOldOrdinaryPaperGamma432,
      actualOldOrdinaryMinusSpin432,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,Matrix.one_apply] <;> ring

theorem actualOldOrdinaryPaperGraphXScale432(f:ℂ)(v:Fin 4→ℂ):
    actualOldOrdinaryPaperGraphX432 (fun i=>f*v i)=f • actualOldOrdinaryPaperGraphX432 v:=by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [actualOldOrdinaryPaperGraphX432,actualOldOrdinaryPaperGBlock432,actualOldOrdinaryPaperGamma432,
      actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,Fin.sum_univ_succ] <;> ring

theorem actualOldOrdinaryPaperGraphYScale432(f:ℂ)(v:Fin 4→ℂ):
    actualOldOrdinaryPaperGraphY432 (fun i=>f*v i)=f • actualOldOrdinaryPaperGraphY432 v:=by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [actualOldOrdinaryPaperGraphY432,actualOldOrdinaryPaperGBlock432,actualOldOrdinaryPaperGamma432,
      actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,Fin.sum_univ_succ] <;> ring

theorem actualOldOrdinaryPaperBandGraphBlocks432(f:ℂ)(v:Fin 4→ℂ)
    (hf:f*(1+actualOldOrdinaryPaperDot432 v)=1):
    let H:=actualOldOrdinaryPaperBandProjection432 f (fun i=>f*v i)
    let X:=actualOldOrdinaryPaperGraphX432 v
    let Y:=actualOldOrdinaryPaperGraphY432 v
    H.submatrix actualOldOrdinaryPlusSpin432 actualOldOrdinaryPlusSpin432=
      f • (1:Matrix (Fin 2) (Fin 2) ℂ) ∧
    H.submatrix actualOldOrdinaryMinusSpin432 actualOldOrdinaryPlusSpin432=f • X ∧
    H.submatrix actualOldOrdinaryPlusSpin432 actualOldOrdinaryMinusSpin432=f • Y ∧
    H.submatrix actualOldOrdinaryMinusSpin432 actualOldOrdinaryMinusSpin432=f • (X*Y):=by
  dsimp
  refine ⟨actualOldOrdinaryPaperBandPlusPlus432 _ _,?_,?_,?_⟩
  · rw [actualOldOrdinaryPaperBandMinusPlus432,actualOldOrdinaryPaperGraphXScale432]
  · rw [actualOldOrdinaryPaperBandPlusMinus432,actualOldOrdinaryPaperGraphYScale432]
  · rw [actualOldOrdinaryPaperBandMinusMinus432,actualOldOrdinaryPaperGraphXY432,smul_smul]
    congr 1
    linear_combination -hf

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperBandPlusPlus432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperBandMinusPlus432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperBandPlusMinus432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperBandMinusMinus432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperBandGraphBlocks432
