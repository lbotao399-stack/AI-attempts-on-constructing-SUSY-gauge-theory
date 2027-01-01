import ActualOldSignedAliasLinePhase432
import ActualOldSignedOneFormAction432

/-! Actual original signed filter transfer across a centered alias.
No division by q, F1, or F2, including zero filters. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldSignedF2EntryPhase432 (step:ActualOrdinaryHistoryStep)(hodd:step.L%2=1)
    (σ:HistSignedCoord)(p:HistMomentum)(l:HistAlias step.L)(I:HistFace 2):
    let k:=histAliasMomentum step.L p l
    histF2Entry step (histSignedMomentum σ k) (actualHistFaceImage432 2 σ.1 I)*
      histFaceSignedPhase σ k I.val=
      histFaceSignedPhase σ p I.val*histF2Entry step k I:=by
  let k:=histAliasMomentum step.L p l
  change histF2Entry step (histSignedMomentum σ k) (actualHistFaceImage432 2 σ.1 I)*
      histFaceSignedPhase σ k I.val=_
  unfold histF2Entry histLocalBoxPower
  rw [actualOldHistBoxSigned432 step.L hodd,actualHistFaceImageVal432]
  rw [Finset.prod_image σ.1.injective.injOn]
  rw [actualHistFacePhaseFactor432,actualHistFacePhaseFactor432]
  have hp:(∏a∈I.val,histLine step.L (histSignedMomentum σ k) (σ.1 a))*
      (∏a∈I.val,actualHistAxisPhase432 σ k a)=
      (∏a∈I.val,actualHistAxisPhase432 σ p a)*(∏a∈I.val,histLine step.L k a):=by
    rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun a _=>actualOldSignedAliasLinePhase432 step σ p l a)
  calc
    _=histBox step.L k^step.J*(actualHistFaceOrientInt432 σ.1 I.val:ℂ)*
      ((∏a∈I.val,histLine step.L (histSignedMomentum σ k) (σ.1 a))*
        (∏a∈I.val,actualHistAxisPhase432 σ k a)):=by ring
    _=_:=by rw [hp];ring

theorem actualOldSignedF2Forward432 (step:ActualOrdinaryHistoryStep)(hodd:step.L%2=1)
    (σ:HistSignedCoord)(p:HistMomentum)(l:HistAlias step.L):
    let k:=histAliasMomentum step.L p l
    histF2Diag step (histSignedMomentum σ k)*histCohomologicalAction 2 σ k=
      histCohomologicalAction 2 σ p*histF2Diag step k:=by
  let k:=histAliasMomentum step.L p l
  ext K I
  change (histF2Diag step (histSignedMomentum σ k)*histCohomologicalAction 2 σ k) K I=
      (histCohomologicalAction 2 σ p*histF2Diag step k) K I
  simp only [histF2Diag,Matrix.diagonal_mul,Matrix.mul_diagonal,actualHistCohomologicalActionEntry432]
  by_cases h:K=actualHistFaceImage432 2 σ.1 I
  · subst K
    simp only [if_true]
    exact actualOldSignedF2EntryPhase432 step hodd σ p l I
  · simp [h]

theorem actualOldSignedF1Forward432 (step:ActualOrdinaryHistoryStep)(hodd:step.L%2=1)
    (σ:HistSignedCoord)(p:HistMomentum)(l:HistAlias step.L):
    let k:=histAliasMomentum step.L p l
    histF1Diag step (histSignedMomentum σ k)*actualOldC1Signed432 σ k=
      actualOldC1Signed432 σ p*histF1Diag step k:=by
  let k:=histAliasMomentum step.L p l
  ext i j
  change (histF1Diag step (histSignedMomentum σ k)*actualOldC1Signed432 σ k) i j=
    (actualOldC1Signed432 σ p*histF1Diag step k) i j
  simp only [histF1Diag,Matrix.diagonal_mul,Matrix.mul_diagonal,actualOldC1SignedEntry432]
  by_cases h:i=σ.1 j
  · subst i
    simp only [if_true,histFilter,actualOldHistBoxSigned432 step.L hodd]
    rw [mul_assoc,actualOldSignedAliasLinePhase432 step σ p l j]
    ring
  · simp [h]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldSignedF2Forward432
#print axioms Step17Source.Occupied.HardTwo.actualOldSignedF1Forward432
