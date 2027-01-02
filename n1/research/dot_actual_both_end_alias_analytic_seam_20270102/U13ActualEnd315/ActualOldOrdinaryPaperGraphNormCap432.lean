import ActualOldOrdinaryPaperSpinGraphBlocks432
/-! Same actual Paper four gamma matrices: every gamma entry
modulus at most1; hence X/Y entries at most4 times actual
four-vector cap. No fitted matrix norm. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryPaperGammaEntryNorm432(k i j:Fin 4):
    ‖actualOldOrdinaryPaperGamma432 k i j‖≤1:=by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [actualOldOrdinaryPaperGamma432,Complex.norm_I]

theorem actualOldOrdinaryPaperGBlockNormCap432(v:Fin 4→ℂ)(V:ℝ)
    (hV:0≤V)(hv:∀k,‖v k‖≤V)(i j:Fin 4):
    ‖actualOldOrdinaryPaperGBlock432 v i j‖≤4*V:=by
  unfold actualOldOrdinaryPaperGBlock432
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply (norm_sum_le _ _).trans
  calc
    _≤∑k:Fin 4,V:=by
      apply Finset.sum_le_sum;intro k _
      rw [norm_mul]
      exact (mul_le_mul (hv k) (actualOldOrdinaryPaperGammaEntryNorm432 k i j) (norm_nonneg _) hV).trans_eq (mul_one _)
    _=_:=by simp [nsmul_eq_mul]

theorem actualOldOrdinaryPaperGraphXNormCap432(v:Fin 4→ℂ)(V:ℝ)
    (hV:0≤V)(hv:∀k,‖v k‖≤V)(i j:Fin 2):
    ‖actualOldOrdinaryPaperGraphX432 v i j‖≤4*V:=by
  unfold actualOldOrdinaryPaperGraphX432
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Matrix.submatrix_apply]
  exact actualOldOrdinaryPaperGBlockNormCap432 v V hV hv _ _

theorem actualOldOrdinaryPaperGraphYNormCap432(v:Fin 4→ℂ)(V:ℝ)
    (hV:0≤V)(hv:∀k,‖v k‖≤V)(i j:Fin 2):
    ‖actualOldOrdinaryPaperGraphY432 v i j‖≤4*V:=by
  unfold actualOldOrdinaryPaperGraphY432
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_I,one_mul,Matrix.submatrix_apply]
  exact actualOldOrdinaryPaperGBlockNormCap432 v V hV hv _ _
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperGammaEntryNorm432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperGBlockNormCap432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperGraphXNormCap432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperGraphYNormCap432
