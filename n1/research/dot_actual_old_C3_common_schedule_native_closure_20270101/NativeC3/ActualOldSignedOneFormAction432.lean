import ActualOldSignedRegularMetric432
import ActualHistoryExteriorSignedSharp432

/-! Literal physical singleton exterior slot identifies actual d1's
four stored-link axes with the same signed cohomological action. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualOldSingletonFace432(i:Fin 4):HistFace 1:=⟨{i},by simp⟩

def actualOldSingletonFaceEquiv432:Fin 4≃HistFace 1:=
  Equiv.ofBijective actualOldSingletonFace432 (by
    constructor
    · intro i j h
      have hh:=congrArg Subtype.val h
      simpa [actualOldSingletonFace432] using hh
    · intro I
      obtain ⟨i,hi⟩:=Finset.card_eq_one.mp I.property
      exact ⟨i,Subtype.ext hi.symm⟩)

def actualOldC1Signed432 (σ:HistSignedCoord)(p:HistMomentum):Matrix (Fin 4) (Fin 4) ℂ:=
  fun i j=>histCohomologicalAction 1 σ p (actualOldSingletonFace432 i) (actualOldSingletonFace432 j)

theorem actualOldC1SignedEntry432 (σ:HistSignedCoord)(p:HistMomentum)(i j:Fin 4):
    actualOldC1Signed432 σ p i j=if i=σ.1 j then actualHistAxisPhase432 σ p j else 0:=by
  unfold actualOldC1Signed432
  rw [actualHistCohomologicalActionEntry432]
  have h:actualHistFaceImage432 1 σ.1 (actualOldSingletonFace432 j)=actualOldSingletonFace432 (σ.1 j):=by
    apply Subtype.ext
    rw [actualHistFaceImageVal432]
    simp [actualOldSingletonFace432]
  rw [h]
  have hh:actualOldSingletonFace432 i=actualOldSingletonFace432 (σ.1 j)↔i=σ.1 j:=by
    exact actualOldSingletonFaceEquiv432.injective.eq_iff
  rw [if_congr hh]
  congr 1
  rw [actualHistFacePhaseFactor432]
  all_goals simp [actualOldSingletonFace432,actualHistFaceOrientInt432,Finset.filter_singleton]

theorem actualOldSignedD1Covariance432 (σ:HistSignedCoord)(p:HistMomentum):
    histD1 (histSignedMomentum σ p)*actualOldC1Signed432 σ p=
      histCohomologicalAction 2 σ p*histD1 p:=by
  ext I j
  have h:=congrArg (fun A:Matrix (HistFace 2) (HistFace 1) ℂ=>A I (actualOldSingletonFace432 j))
    (actualHistDnextSignedCovariance432 1 σ p)
  simp only [Matrix.mul_apply] at h
  rw [←Equiv.sum_comp actualOldSingletonFaceEquiv432
    (fun K:HistFace 1=>histDnext 1 (histSignedMomentum σ p) I K*
      histCohomologicalAction 1 σ p K (actualOldSingletonFace432 j))] at h
  exact h

theorem actualOldC1SignedSharpUnit432 (σ:HistSignedCoord)(p:HistMomentum):
    (actualOldC1Signed432 σ (-p))ᵀ*actualOldC1Signed432 σ p=1:=by
  ext i j
  have h:=congrArg (fun A:Matrix (HistFace 1) (HistFace 1) ℂ=>
      A (actualOldSingletonFace432 i) (actualOldSingletonFace432 j))
    (actualHistCohomologicalSharpMul432 1 σ p)
  simp only [Matrix.mul_apply,Matrix.transpose_apply] at h
  rw [←Equiv.sum_comp actualOldSingletonFaceEquiv432
    (fun K:HistFace 1=>histCohomologicalAction 1 σ (-p) K (actualOldSingletonFace432 i)*
      histCohomologicalAction 1 σ p K (actualOldSingletonFace432 j))] at h
  change (∑k:Fin 4,actualOldC1Signed432 σ (-p) k i*actualOldC1Signed432 σ p k j)=_
    at h
  change (∑k:Fin 4,actualOldC1Signed432 σ (-p) k i*actualOldC1Signed432 σ p k j)=_
  simpa only [Matrix.one_apply,show actualOldSingletonFace432 i=actualOldSingletonFace432 j↔i=j
    from actualOldSingletonFaceEquiv432.injective.eq_iff] using h

theorem actualOldSignedD1StarCovariance432 (σ:HistSignedCoord)(p:HistMomentum):
    histD1star (histSignedMomentum σ p)*histCohomologicalAction 2 σ p=
      actualOldC1Signed432 σ p*histD1star p:=by
  have h:=congrArg Matrix.transpose (actualOldSignedD1Covariance432 σ (-p))
  simp only [Matrix.transpose_mul,actualHistSignedMomentumNeg432] at h
  change (actualOldC1Signed432 σ (-p))ᵀ * histD1star (histSignedMomentum σ p)=
    histD1star p*(histCohomologicalAction 2 σ (-p))ᵀ at h
  have h1:=actualOldC1SignedSharpUnit432 σ p
  have h2:=actualHistCohomologicalSharpMul432 2 σ p
  calc
    _=(actualOldC1Signed432 σ p*(actualOldC1Signed432 σ (-p))ᵀ)*
        (histD1star (histSignedMomentum σ p)*histCohomologicalAction 2 σ p):=by
      have hI:actualOldC1Signed432 σ p*(actualOldC1Signed432 σ (-p))ᵀ=1:=
        mul_eq_one_comm.mp h1
      rw [hI,Matrix.one_mul]
    _=actualOldC1Signed432 σ p*((actualOldC1Signed432 σ (-p))ᵀ*
          histD1star (histSignedMomentum σ p))*histCohomologicalAction 2 σ p:=by
      simp only [Matrix.mul_assoc]
    _=actualOldC1Signed432 σ p*(histD1star p*(histCohomologicalAction 2 σ (-p))ᵀ)*
         histCohomologicalAction 2 σ p:=by rw [h]
    _=_:=by simp only [Matrix.mul_assoc,h2,Matrix.mul_one]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldSignedD1Covariance432
#print axioms Step17Source.Occupied.HardTwo.actualOldSignedD1StarCovariance432
