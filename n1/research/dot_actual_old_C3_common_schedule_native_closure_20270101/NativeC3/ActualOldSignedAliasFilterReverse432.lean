import ActualOldSignedAliasFilterCochain432

/-! True analytic transpose reverse line filters from the actual signed
forward phase at negative momentum and reflected alias. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldSignedFilterReverseAlgebra432 {I:Type}[Fintype I][DecidableEq I]
    (F G C D A B:Matrix I I ℂ)(h:F*C=D*G)(hC:Cᵀ*A=1)(hD:Dᵀ*B=1):
    Fᵀ*B=A*Gᵀ:=by
  have ht:=congrArg Matrix.transpose h
  simp only [Matrix.transpose_mul] at ht
  have hC':A*Cᵀ=1:=mul_eq_one_comm.mp hC
  calc
    _=(A*Cᵀ)*(Fᵀ*B):=by rw [hC',Matrix.one_mul]
    _=A*(Cᵀ*Fᵀ)*B:=by simp only [Matrix.mul_assoc]
    _=A*(Gᵀ*Dᵀ)*B:=by rw [ht]
    _=A*(Gᵀ*(Dᵀ*B)):=by simp only [Matrix.mul_assoc]
    _=_:=by rw [hD,Matrix.mul_one]

theorem actualOldSignedF1Reverse432 (step:ActualOrdinaryHistoryStep)(hodd:step.L%2=1)
    (σ:HistSignedCoord)(p:HistMomentum)(l:HistAlias step.L):
    let k:=histAliasMomentum step.L p l
    histF1Diag step (-(histSignedMomentum σ k))*actualOldC1Signed432 σ p=
      actualOldC1Signed432 σ k*histF1Diag step (-k):=by
  let k:=histAliasMomentum step.L p l
  have h:=actualOldSignedF1Forward432 step hodd σ (-p) (actualOrdinaryNegativeAlias step l)
  dsimp only at h
  rw [actualOrdinaryNegativeAliasMomentum step hodd p l,actualHistSignedMomentumNeg432] at h
  have hh:=actualOldSignedFilterReverseAlgebra432 _ _ _ _ _ _ h
    (actualOldC1SignedSharpUnit432 σ k) (actualOldC1SignedSharpUnit432 σ p)
  simpa only [histF1Diag,Matrix.diagonal_transpose] using hh

theorem actualOldSignedF2Reverse432 (step:ActualOrdinaryHistoryStep)(hodd:step.L%2=1)
    (σ:HistSignedCoord)(p:HistMomentum)(l:HistAlias step.L):
    let k:=histAliasMomentum step.L p l
    histF2Diag step (-(histSignedMomentum σ k))*histCohomologicalAction 2 σ p=
      histCohomologicalAction 2 σ k*histF2Diag step (-k):=by
  let k:=histAliasMomentum step.L p l
  have h:=actualOldSignedF2Forward432 step hodd σ (-p) (actualOrdinaryNegativeAlias step l)
  dsimp only at h
  rw [actualOrdinaryNegativeAliasMomentum step hodd p l,actualHistSignedMomentumNeg432] at h
  have hh:=actualOldSignedFilterReverseAlgebra432 _ _ _ _ _ _ h
    (actualHistCohomologicalSharpMul432 2 σ k) (actualHistCohomologicalSharpMul432 2 σ p)
  simpa only [histF2Diag,Matrix.diagonal_transpose] using hh

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldSignedF1Reverse432
#print axioms Step17Source.Occupied.HardTwo.actualOldSignedF2Reverse432
