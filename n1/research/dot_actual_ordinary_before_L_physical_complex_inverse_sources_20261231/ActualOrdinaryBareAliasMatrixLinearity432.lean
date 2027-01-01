import ActualOrdinaryBareL0SharpReal432

/-! Exact finite unit-column matrix of the literal physical
linear rows on the actual one-colour alias fibre. No assigned
numerical matrix independent of the physical alias formulas. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix

theorem actualOrdinaryRouteCoeffScale432 (p:HistMomentum)(z:ℂ)(a:Fin 4→ℂ)(r:List Step):
    actualPhysicalRouteWaveCoeff432 p (fun i=>z*a i) r=z*actualPhysicalRouteWaveCoeff432 p a r:=by
  induction r with
  | nil=>simp [actualPhysicalRouteWaveCoeff432]
  | cons s r ih=>
    rw [actualPhysicalRouteWaveCoeff432,actualPhysicalRouteWaveCoeff432,ih]
    cases s <;> simp [actualPhysicalStepAmplitude432,mul_add] <;> ring

theorem actualOrdinaryPairLaurentScale432 {I:Type}[Fintype I][Nonempty I][DecidableEq I]
    (lift:I→LiftVector)(p:HistMomentum)(z:ℂ)(a:Fin 4→ℂ)(i:I):
    actualPhysicalPairLaurent432 lift p (fun j=>z*a j) i=z*actualPhysicalPairLaurent432 lift p a i:=by
  unfold actualPhysicalPairLaurent432
  simp_rw [actualOrdinaryRouteCoeffScale432,mul_left_comm _ z,←Finset.mul_sum]
  ring

theorem actualRectangleCenteredPairScale432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (z:ℂ)(a:Fin 4→ℂ)(r:HistAlias step.L):
    actualRectangleCenteredPairMode432 step p (fun i=>z*a i) r=
      z*actualRectangleCenteredPairMode432 step p a r:=by
  unfold actualRectangleCenteredPairMode432
  simp_rw [actualOrdinaryPairLaurentScale432,←Finset.mul_sum]
  ring

theorem actualOrdinaryAliasXScale432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (z:ℂ)(a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ):
    actualPhysicalX0AliasMode432 step p (fun l i=>z*a l i) (z*χ)=
      fun l=>z*actualPhysicalX0AliasMode432 step p a χ l:=by
  funext l
  unfold actualPhysicalX0AliasMode432 actualPhysicalResidueAnalysis432 actualPhysicalX0ResidueMode432
  simp_rw [actualRectangleCenteredPairScale432,←Finset.mul_sum,←mul_sub,mul_left_comm _ z]
  simp_rw [←Finset.mul_sum]
  ring

theorem actualOrdinaryAliasL0Scale432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (z:ℂ)(a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ):
    actualOrdinaryL0ScalarAliasMode432 step p (fun l i=>z*a l i) (z*χ)=
      fun l=>z*actualOrdinaryL0ScalarAliasMode432 step p a χ l:=by
  funext l
  unfold actualOrdinaryL0ScalarAliasMode432
  rw [actualOrdinaryAliasXScale432]
  simp_rw [mul_left_comm _ z,←Finset.mul_sum]
  ring

def actualOrdinaryAliasL0Linear432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum):
    (ActualOrdinaryAliasJointIndex432 step→ℂ)→ₗ[ℂ](HistAlias step.L→ℂ) where
  toFun v:=actualOrdinaryL0ScalarAliasMode432 step p (fun l i=>v (.inl(l,i))) (v (.inr ()))
  map_add' v w:=by
    exact actualOrdinaryAliasL0Add432 step p _ _ _ _
  map_smul' z v:=by
    exact actualOrdinaryAliasL0Scale432 step p z _ _

def actualOrdinaryAliasNoiseLinear432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum):
    (ActualOrdinaryAliasJointIndex432 step→ℂ)→ₗ[ℂ](Fin 4→ℂ) where
  toFun v:=actualOrdinaryAliasNoiseMode432 step p (fun l i=>v (.inl(l,i))) (v (.inr ()))
  map_add' v w:=by
    funext i
    simp [actualOrdinaryAliasNoiseMode432,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' z v:=by
    funext i
    simp [actualOrdinaryAliasNoiseMode432,Pi.smul_apply,smul_eq_mul,mul_comm,mul_left_comm,
      ←Finset.mul_sum,mul_sub]
    ring

theorem actualOrdinaryAliasUnitExpansion432 (step:ActualOrdinaryHistoryStep)
    (v:ActualOrdinaryAliasJointIndex432 step→ℂ):
    v=∑j:ActualOrdinaryAliasJointIndex432 step,v j • actualOrdinaryAliasUnit432 step j:=by
  classical
  funext j
  simp [actualOrdinaryAliasUnit432,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem actualOrdinaryAliasL0MatrixRead432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (v:ActualOrdinaryAliasJointIndex432 step→ℂ):
    actualOrdinaryAliasL0Matrix432 step p *ᵥ v=
      actualOrdinaryL0ScalarAliasMode432 step p (fun l i=>v (.inl(l,i))) (v (.inr ())) :=by
  let T:=actualOrdinaryAliasL0Linear432 step p
  have h:T v=∑j:ActualOrdinaryAliasJointIndex432 step,v j • T (actualOrdinaryAliasUnit432 step j):=by
    rw [←map_sum]
    simp_rw [←map_smul]
    rw [←actualOrdinaryAliasUnitExpansion432]
  funext i
  change (∑j:ActualOrdinaryAliasJointIndex432 step,T (actualOrdinaryAliasUnit432 step j) i*v j)=T v i
  rw [h,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [Pi.smul_apply,smul_eq_mul,mul_comm]

theorem actualOrdinaryAliasNoiseMatrixRead432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (v:ActualOrdinaryAliasJointIndex432 step→ℂ):
    actualOrdinaryAliasNoiseMatrix432 step p *ᵥ v=
      fun i=>actualOrdinaryAliasNoiseMode432 step p (fun l d=>v (.inl(l,d))) (v (.inr ())) i:=by
  let T:=actualOrdinaryAliasNoiseLinear432 step p
  have h:T v=∑j:ActualOrdinaryAliasJointIndex432 step,v j • T (actualOrdinaryAliasUnit432 step j):=by
    rw [←map_sum]
    simp_rw [←map_smul]
    rw [←actualOrdinaryAliasUnitExpansion432]
  funext i
  change (∑j:ActualOrdinaryAliasJointIndex432 step,T (actualOrdinaryAliasUnit432 step j) i*v j)=T v i
  rw [h,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [Pi.smul_apply,smul_eq_mul,mul_comm]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryAliasL0MatrixRead432
#print axioms Step17Source.Occupied.Marked.actualOrdinaryAliasNoiseMatrixRead432
