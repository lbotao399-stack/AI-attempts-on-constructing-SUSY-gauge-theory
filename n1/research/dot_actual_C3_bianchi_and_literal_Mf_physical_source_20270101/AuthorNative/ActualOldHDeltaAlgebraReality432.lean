import ActualOldTMatrixRealityFactors432
set_option maxHeartbeats 500000
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
theorem actualHDeltaFormStar432(I:Finset (Fin 4))
    (H Hn:ℂ)(R Rn A An G Gn:Fin 4→ℂ)
    (hH:Hn=star H)(hR:∀i,Rn i=star (R i))(hA:∀i,An i=star (A i))(hG:∀i,Gn i=star (G i)):
    Hn*(∑i∈I,∑j∈I,if i<j then (Rn i*Gn j+An i*Rn j)/(Gn i*Gn j) else 0)=
      star (H*(∑i∈I,∑j∈I,if i<j then (R i*G j+A i*R j)/(G i*G j) else 0)):=by
  rw [hH,star_mul',star_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h:i<j
  · simp [h,hR,hA,hG,star_div₀,star_add,star_mul']
  · simp [h]
theorem actualOldHDeltaReality432(S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hodd:step.L%2=1)(p:HistMomentum)
    (hp:ActualHistoryRealCube432 p)(hEven:ActualHistoryEvenSplit432 S)
    (hPos:ActualHistoryPositiveSplitRealCube432 S)
    (hOPos:ActualHistoryRealPositiveSplit432 (actualOrdinaryPoleStep S step) p)
    (hSafe:∀l:HistAlias step.L,l≠histPrincipalAlias step.L step.hL→
      S.s (histAliasMomentum step.L p l)≠0)
    (hH:actualRegularHsymbol S (-(histScale step.L p))=(actualRegularHsymbol S (histScale step.L p)).map star):
    actualHDelta S step (-p)=(actualHDelta S step p).map star:=by
  change Matrix.diagonal (actualHDeltaEntry S step (-p))=(Matrix.diagonal (actualHDeltaEntry S step p)).map star
  apply actualHistDiagReverseConj432 (actualHDeltaEntry S step p) (actualHDeltaEntry S step (-p))
  intro I
  let k:=histScale step.L p
  let O:=actualOrdinaryPoleStep S step
  let R:=histOneStepRemainder S step p
  let Rn:=histOneStepRemainder S step (-p)
  let A:=histOneStepNumerator S step p
  let An:=histOneStepNumerator S step (-p)
  let G:=O.Ghat p
  let Gn:=O.Ghat (-p)
  have hR:∀i,Rn i=star (R i):=actualOldOneStepRemainderReality432 S step hodd p hp hEven hPos hSafe
  have hA:∀i,An i=star (A i):=actualOldOneStepNumeratorReality432 S step p hp hEven hPos
  have hG:∀i,Gn i=star (G i):=
    actualOldGhatReverseConj432 O (actualOrdinaryEvenSplitStep432 S step hEven hodd) p hOPos
  have hE:actualRegularHentry S (-k) I=star (actualRegularHentry S k I):=by
    have he:=congrFun (congrFun hH I) I
    change Matrix.diagonal (actualRegularHentry S (-k)) I I=
      (Matrix.diagonal (actualRegularHentry S k)).map star I I at he
    simpa only [Matrix.map_apply,Matrix.diagonal_apply_eq] using he
  have h:=actualHDeltaFormStar432 I.val (actualRegularHentry S k I)
    (actualRegularHentry S (-k) I) R Rn A An G Gn hE hR hA hG
  unfold actualHDeltaEntry
  rw [actualHistScaleNeg432]
  exact h
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldHDeltaReality432
