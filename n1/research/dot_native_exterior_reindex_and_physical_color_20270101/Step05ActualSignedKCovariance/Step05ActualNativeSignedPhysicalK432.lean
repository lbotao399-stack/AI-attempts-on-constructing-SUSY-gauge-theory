import ActualOldSignedRegularMetric432
import ActualOldSignedOneFormAction432
import ActualHistoryCurvatureRankOne432

/-! Exact covariance of the actual original curvature Hessian under the
signed stored-link cochain action. The transpose at -p is literal. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
theorem rawTopNativeSignedKCovariance432(S:ActualDiagonalPoleSplit)(σ:HistSignedCoord)
    (h:ActualOldSignedHistorySplit432 S σ)(p:HistMomentum):
    actualHistCurvatureK432 S (histSignedMomentum σ p)*actualOldC1Signed432 σ p=
      actualOldC1Signed432 σ p*actualHistCurvatureK432 S p:=by
  let pp:=histSignedMomentum σ p
  let C1:=actualOldC1Signed432 σ p
  let C2:=histCohomologicalAction 2 σ p
  let H:=actualRegularHsymbol S p
  let Hp:=actualRegularHsymbol S pp
  have hd:histD1 pp*C1=C2*histD1 p:=actualOldSignedD1Covariance432 σ p
  have hh:Hp*C2=C2*H:=actualOldSignedRegularHMatrix432 S σ h p
  have hs:histD1star pp*C2=C1*histD1star p:=actualOldSignedD1StarCovariance432 σ p
  change (histD1star pp*Hp*histD1 pp)*C1=C1*(histD1star p*H*histD1 p)
  calc
    _=histD1star pp*(Hp*(histD1 pp*C1)):=by simp only [Matrix.mul_assoc]
    _=histD1star pp*((Hp*C2)*histD1 p):=by rw [hd,Matrix.mul_assoc]
    _=histD1star pp*((C2*H)*histD1 p):=by rw [hh]
    _=(histD1star pp*C2)*H*histD1 p:=by simp only [Matrix.mul_assoc]
    _=_:=by rw [hs];simp only [Matrix.mul_assoc]

theorem rawTopNativeSignedKSharpGram432(S:ActualDiagonalPoleSplit)(σ:HistSignedCoord)
    (h:ActualOldSignedHistorySplit432 S σ)(p:HistMomentum):
    (actualOldC1Signed432 σ (-p))ᵀ*actualHistCurvatureK432 S (histSignedMomentum σ p)*
      actualOldC1Signed432 σ p=actualHistCurvatureK432 S p:=by
  rw [Matrix.mul_assoc,rawTopNativeSignedKCovariance432 S σ h,
    ←Matrix.mul_assoc,actualOldC1SignedSharpUnit432,Matrix.one_mul]
theorem rawTopNativeSignedC1RealStar432(σ:HistSignedCoord)(p:HistMomentum)
    (hp:∀i,(p i).im=0):
    (actualOldC1Signed432 σ p)ᴴ=(actualOldC1Signed432 σ (-p))ᵀ:=by
  ext i j
  rw [Matrix.conjTranspose_apply,Matrix.transpose_apply,
    actualOldC1SignedEntry432,actualOldC1SignedEntry432]
  by_cases h:j=σ.1 i
  · rw [if_pos h,if_pos h]
    have hc:star (p i)=p i:=by apply Complex.ext <;> simp [hp i]
    unfold actualHistAxisPhase432 histAxisSign
    by_cases hb:σ.2 i
    · simp only [hb,if_true,Pi.neg_apply]
      change (starRingEnd ℂ) (-1 * Complex.exp (-Complex.I * p i)) = _
      have hc':(starRingEnd ℂ) (p i)=p i:=hc
      rw [map_mul,map_neg,map_one,←Complex.exp_conj,map_mul,map_neg,Complex.conj_I,hc']
      congr 2
      ring
    · simp [hb]
  · simp [h]

theorem rawTopNativeSignedKRealGram432(S:ActualDiagonalPoleSplit)(σ:HistSignedCoord)
    (h:ActualOldSignedHistorySplit432 S σ)(p:HistMomentum)(hp:∀i,(p i).im=0):
    (actualOldC1Signed432 σ p)ᴴ*actualHistCurvatureK432 S (histSignedMomentum σ p)*
      actualOldC1Signed432 σ p=actualHistCurvatureK432 S p:=by
  rw [rawTopNativeSignedC1RealStar432 σ p hp,rawTopNativeSignedKSharpGram432 S σ h p]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.rawTopNativeSignedKCovariance432
#print axioms Step17Source.Occupied.HardTwo.rawTopNativeSignedKSharpGram432

#print axioms Step17Source.Occupied.HardTwo.rawTopNativeSignedC1RealStar432
#print axioms Step17Source.Occupied.HardTwo.rawTopNativeSignedKRealGram432
