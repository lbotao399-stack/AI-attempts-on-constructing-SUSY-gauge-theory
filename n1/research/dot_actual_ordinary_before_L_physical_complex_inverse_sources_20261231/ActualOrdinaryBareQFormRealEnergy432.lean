import ActualOrdinaryBareAliasMatrixLinearity432

/-! Actual real fibre Q form equals the exact physical scalar
energy already estimated. Fine L^4 counting, one κ soft row,
and L^4 site L0 completion, with analytic sharp specialized to
the genuine real Hermitian adjoint. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualOrdinaryAliasPair432 {I:Type}[Fintype I](u v:I→ℂ):ℂ:=∑i:I,star (u i)*v i

theorem actualOrdinaryAliasMatrixGramPair432 {I J:Type}[Fintype I][Fintype J]
    (A:Matrix I J ℂ)(v:J→ℂ):
    actualOrdinaryAliasPair432 v ((Aᴴ*A)*ᵥ v)=
      ∑i:I,((‖(A*ᵥ v) i‖^2:ℝ):ℂ):=by
  rw [←Matrix.mulVec_mulVec]
  let w:=A*ᵥ v
  unfold actualOrdinaryAliasPair432
  change (∑j:J,star (v j)*(Aᴴ*ᵥ w) j)=_
  unfold Matrix.mulVec dotProduct
  simp_rw [Matrix.conjTranspose_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [←mul_assoc,←Finset.sum_mul,←map_mul,←map_sum]
  change star (w i)*w i=_
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem actualOrdinaryBareCurvatureBlockPair432 (steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(hr:∀i,(p i).im=0)
    (v:ActualOrdinaryAliasJointIndex432 step→ℂ):
    actualOrdinaryAliasPair432 v ((actualOrdinaryBareAliasCurvatureBlock432 steps step p)*ᵥ v)=
      ∑l:HistAlias step.L,
        actualHistorySixFaceGram432 (actualOrdinaryBareDiagonalHistory432 steps)
          (histAliasMomentum step.L p l) (fun j=>v (.inl (l,j))) (fun j=>v (.inl (l,j))):=by
  classical
  unfold actualOrdinaryAliasPair432
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
    actualOrdinaryBareAliasCurvatureBlock432,zero_mul,mul_zero,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro l _
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq']
  rw [actualHistorySixFaceKPair432 _ _ (by intro i; simp [histAliasMomentum,Complex.div_natCast_im,hr])]
  rfl

theorem actualOrdinaryBareQFormRealEnergy432 (steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(p:HistMomentum)(hr:∀i,(p i).im=0)
    (v:ActualOrdinaryAliasJointIndex432 step→ℂ):
    (actualOrdinaryAliasPair432 v ((actualOrdinaryBareQForm432 steps step p)*ᵥ v)).re=
      actualOrdinaryBareCompletedEnergy432 steps step p
        (fun l i=>v (.inl(l,i))) (v (.inr ())) :=by
  unfold actualOrdinaryBareQForm432
  rw [actualOrdinaryAliasNoiseSharpReal432 step hOdd p hr,
    actualOrdinaryAliasL0SharpReal432 step hOdd p hr]
  simp_rw [Matrix.add_mulVec,Matrix.smul_mulVec]
  unfold actualOrdinaryAliasPair432
  simp_rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,mul_left_comm _ ((step.L:ℂ)^4),
    mul_left_comm _ (step.κ:ℂ),←Finset.mul_sum]
  change (((step.L:ℂ)^4)*actualOrdinaryAliasPair432 v
      (actualOrdinaryBareAliasCurvatureBlock432 steps step p *ᵥ v)+
      (step.κ:ℂ)*actualOrdinaryAliasPair432 v
        ((actualOrdinaryAliasNoiseMatrix432 step p)ᴴ*actualOrdinaryAliasNoiseMatrix432 step p*ᵥ v)+
      ((step.L:ℂ)^4)*actualOrdinaryAliasPair432 v
        ((actualOrdinaryAliasL0Matrix432 step p)ᴴ*actualOrdinaryAliasL0Matrix432 step p*ᵥ v)).re=_
  rw [actualOrdinaryBareCurvatureBlockPair432 steps step p hr,
    actualOrdinaryAliasMatrixGramPair432,actualOrdinaryAliasMatrixGramPair432,
    actualOrdinaryAliasNoiseMatrixRead432,actualOrdinaryAliasL0MatrixRead432]
  simp [actualOrdinaryBareCompletedEnergy432,actualOrdinaryBareAliasFineEnergy432,
    actualOrdinaryAliasNoiseEnergy432,actualOrdinaryAliasSiteNormSq432,Complex.mul_re]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryBareQFormRealEnergy432
