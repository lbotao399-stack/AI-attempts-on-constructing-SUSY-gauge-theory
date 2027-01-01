import ActualOldSignedHistorySplit432

/-! Actual bare history signed regular H and diagonal G covariance
on literal sorted physical cochain action (not a Euclidean rotation
of arbitrary row tensors). -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldSignedQPair432 (σ:HistSignedCoord)(p:HistMomentum)(i:Fin 4):
    histQ (histSignedMomentum σ p) (σ.1 i)*histQstar (histSignedMomentum σ p) (σ.1 i)=
      histQ p i*histQstar p i:=by
  simp only [histQstar,histQ,histSignedMomentum,Equiv.symm_apply_apply,Pi.neg_apply,histAxisSign]
  by_cases h:σ.2 i <;> simp [h] <;> ring

theorem actualOldSignedRegularHscalar432 (S:ActualDiagonalPoleSplit)(σ:HistSignedCoord)
    (h:ActualOldSignedHistorySplit432 S σ)(p:HistMomentum):
    actualRegularHscalar S (histSignedMomentum σ p)=actualRegularHscalar S p:=by
  unfold actualRegularHscalar
  rw [h.b,←actualHistSignedMomentumNeg432,h.b]
  congr 1
  rw [←Equiv.sum_comp σ.1 (fun i=>histQ (histSignedMomentum σ p) i*
      histQstar (histSignedMomentum σ p) i*S.rem (histSignedMomentum σ p) i/
      (S.a (histSignedMomentum σ p) i*S.Ghat (histSignedMomentum σ p) i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [actualOldSignedQPair432 σ p i,h.rem,h.a,actualOldSignedHistoryGhat432 S σ h]

theorem actualOldSignedRegularHentry432 (S:ActualDiagonalPoleSplit)(σ:HistSignedCoord)
    (h:ActualOldSignedHistorySplit432 S σ)(p:HistMomentum)(I:HistFace 2):
    actualRegularHentry S (histSignedMomentum σ p) (actualHistFaceImage432 2 σ.1 I)=
      actualRegularHentry S p I:=by
  unfold actualRegularHentry
  rw [actualOldSignedRegularHscalar432 S σ h,actualHistFaceImageVal432]
  congr 2
  rw [Finset.prod_image]
  · exact Finset.prod_congr rfl (fun i _=>actualOldSignedHistoryGhat432 S σ h p i)
  · exact σ.1.injective.injOn

theorem actualOldSignedRegularHMatrix432 (S:ActualDiagonalPoleSplit)(σ:HistSignedCoord)
    (h:ActualOldSignedHistorySplit432 S σ)(p:HistMomentum):
    actualRegularHsymbol S (histSignedMomentum σ p)*histCohomologicalAction 2 σ p=
      histCohomologicalAction 2 σ p*actualRegularHsymbol S p:=by
  ext K I
  rw [actualRegularHsymbol,Matrix.diagonal_mul,actualRegularHsymbol,Matrix.mul_diagonal]
  rw [actualHistCohomologicalActionEntry432]
  by_cases he:K=actualHistFaceImage432 2 σ.1 I
  · subst K
    rw [actualOldSignedRegularHentry432 S σ h,if_pos rfl]
    ring
  · simp [he]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldSignedRegularHscalar432
#print axioms Step17Source.Occupied.HardTwo.actualOldSignedRegularHMatrix432
