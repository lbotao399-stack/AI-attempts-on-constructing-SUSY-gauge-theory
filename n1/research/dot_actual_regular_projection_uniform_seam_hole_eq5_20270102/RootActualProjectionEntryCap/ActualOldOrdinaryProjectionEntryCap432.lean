import ActualOldOrdinaryVariableBandGraphBlocks432
/-! Uniform entrywise cap for the literal old 4×4 regular projection
from actual f=D/H and w=Num/H. Fixed four-by-four algebra only;
no assumed Gram inverse, no change of spin representation. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryGammaEntryCap432(k i j:Fin 4):
    ‖actualOldOrdinaryPaperGamma432 k i j‖≤1:=by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [actualOldOrdinaryPaperGamma432,Complex.norm_I]

theorem actualOldOrdinaryGammaFiveEntryCap432(i j:Fin 4):
    ‖actualOldOrdinaryPaperGammaFive432 i j‖≤1:=by
  fin_cases i <;> fin_cases j <;> simp [actualOldOrdinaryPaperGammaFive432]

theorem actualOldOrdinaryOneEntryCap432(i j:Fin 4):
    ‖(1:Matrix (Fin 4) (Fin 4) ℂ) i j‖≤1:=by
  by_cases h:i=j <;> simp [Matrix.one_apply,h]

theorem actualOldOrdinaryPaperProjectionEntryCap432(f:ℂ)(w:Fin 4→ℂ)(F W:ℝ)
    (hF:‖f‖≤F)(hW:∀k,‖w k‖≤W)(i j:Fin 4):
    ‖actualOldOrdinaryPaperBandProjection432 f w i j‖≤(1+4*(2*F+1+8*W))/2:=by
  let G:=actualOldOrdinaryPaperGBlock432 w
  let X:Matrix (Fin 4) (Fin 4) ℂ:=(2*f-1) • (1:Matrix (Fin 4) (Fin 4) ℂ)+(2*I:ℂ) • G
  have hF0:0≤F:=(norm_nonneg f).trans hF
  have hW0:0≤W:=(norm_nonneg (w 0)).trans (hW 0)
  have hG(a b:Fin 4):‖G a b‖≤4*W:=by
    change ‖(∑k:Fin 4,w k • actualOldOrdinaryPaperGamma432 k) a b‖≤_
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    calc
      _≤∑k:Fin 4,‖w k*actualOldOrdinaryPaperGamma432 k a b‖:=norm_sum_le _ _
      _≤∑k:Fin 4,W:=Finset.sum_le_sum fun k _=>by
        rw [norm_mul]
        exact (mul_le_mul (hW k) (actualOldOrdinaryGammaEntryCap432 k a b) (norm_nonneg _) hW0).trans_eq (by ring)
      _=4*W:=by simp [nsmul_eq_mul]
  have hX(a b:Fin 4):‖X a b‖≤2*F+1+8*W:=by
    change ‖((2*f-1) • (1:Matrix (Fin 4) (Fin 4) ℂ)+(2*I:ℂ) • G) a b‖≤_
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    have htwo:‖2*f-1‖≤2*F+1:=by
      have h:=norm_sub_le (2*f) (1:ℂ)
      rw [norm_mul] at h
      norm_num at h
      linarith
    calc
      _≤‖(2*f-1)*(1:Matrix (Fin 4) (Fin 4) ℂ) a b‖+‖(2*I)*G a b‖:=norm_add_le _ _
      _≤(2*F+1)+2*(4*W):=by
        rw [norm_mul,norm_mul,norm_mul,Complex.norm_I]
        norm_num
        apply add_le_add
        · exact (mul_le_mul htwo (actualOldOrdinaryOneEntryCap432 a b) (norm_nonneg _) (by positivity)).trans_eq (by ring)
        · gcongr;exact hG a b
      _=_:=by ring
  have hGX:‖(actualOldOrdinaryPaperGammaFive432*X) i j‖≤4*(2*F+1+8*W):=by
    rw [Matrix.mul_apply]
    calc
      _≤∑k:Fin 4,‖actualOldOrdinaryPaperGammaFive432 i k*X k j‖:=norm_sum_le _ _
      _≤∑k:Fin 4,(2*F+1+8*W):=Finset.sum_le_sum fun k _=>by
        rw [norm_mul]
        exact (mul_le_mul (actualOldOrdinaryGammaFiveEntryCap432 i k) (hX k j) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
      _=_:=by simp [nsmul_eq_mul] <;> ring
  change ‖((1/2:ℂ) • ((1:Matrix (Fin 4) (Fin 4) ℂ)+actualOldOrdinaryPaperGammaFive432*X)) i j‖≤_
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,norm_mul]
  have h:=norm_add_le ((1:Matrix (Fin 4) (Fin 4) ℂ) i j) ((actualOldOrdinaryPaperGammaFive432*X) i j)
  norm_num
  linarith [add_le_add (actualOldOrdinaryOneEntryCap432 i j) hGX]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryGammaEntryCap432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryGammaFiveEntryCap432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryOneEntryCap432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperProjectionEntryCap432
