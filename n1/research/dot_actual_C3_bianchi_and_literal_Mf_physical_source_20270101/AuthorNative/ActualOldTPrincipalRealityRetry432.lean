import ActualOldHDeltaAlgebraReality432
import ActualOldTNonprincipalAlgebra432

/-! Literal corrected principal T conjugation. The exact same
incoming Hdelta prefactor and two one-step factors are retained. -/
set_option maxHeartbeats 500000
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldY0Reality432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)
    (hS:actualRegularHscalar S (-histScale step.L p)=star (actualRegularHscalar S (histScale step.L p)))
    (hO:actualRegularHscalar (actualOrdinaryPoleStep S step) (-p)=star (actualRegularHscalar (actualOrdinaryPoleStep S step) p)):
    actualY0Regular S step (-p)=star (actualY0Regular S step p):=by
  let k:=histScale step.L p
  have hk:=actualHistoryRealCubeScale432 step.L step.hL p hp
  have hf:histLocalBoxPower step (-k)=star (histLocalBoxPower step k):=by
    unfold histLocalBoxPower
    rw [actualHistBoxConj432 step.L k (fun j=>(hk j).1),star_pow]
  have hfn:histLocalBoxPower step k=star (histLocalBoxPower step (-k)):=by rw [hf,star_star]
  change histLocalBoxPower step (histScale step.L (-p))*histLocalBoxPower step (-histScale step.L (-p))*
      actualRegularHscalar (actualOrdinaryPoleStep S step) (-p)/actualRegularHscalar S (histScale step.L (-p))=
    star (histLocalBoxPower step k*histLocalBoxPower step (-k)*actualRegularHscalar (actualOrdinaryPoleStep S step) p/actualRegularHscalar S k)
  rw [actualHistScaleNeg432,neg_neg,star_div₀,star_mul',star_mul',←hS,←hO]
  change histLocalBoxPower step (-k)*histLocalBoxPower step k*actualRegularHscalar (actualOrdinaryPoleStep S step) (-p)/actualRegularHscalar S (-k)=_
  rw [←hf,←hfn]

theorem actualOldTPrincipalReality432(S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hodd:step.L%2=1)(p:HistMomentum)
    (hp:ActualHistoryRealCube432 p)(hEven:ActualHistoryEvenSplit432 S)
    (hPos:ActualHistoryPositiveSplitRealCube432 S)
    (hOPos:ActualHistoryRealPositiveSplit432 (actualOrdinaryPoleStep S step) p)
    (hSafe:∀l:HistAlias step.L,l≠histPrincipalAlias step.L step.hL→
      S.s (histAliasMomentum step.L p l)≠0)
    (hH:actualRegularHsymbol S (-histScale step.L p)=(actualRegularHsymbol S (histScale step.L p)).map star)
    (hS:actualRegularHscalar S (-histScale step.L p)=star (actualRegularHscalar S (histScale step.L p)))
    (hO:actualRegularHscalar (actualOrdinaryPoleStep S step) (-p)=star (actualRegularHscalar (actualOrdinaryPoleStep S step) p)):
    actualTPrincipalSymbol S step (-p)=(actualTPrincipalSymbol S step p).map star:=by
  let k:=histScale step.L p
  let O:=actualOrdinaryPoleStep S step
  have hk:=actualHistoryRealCubeScale432 step.L step.hL p hp
  have hkn:∀j,((-k) j).im=0:=by intro j; rw [Pi.neg_apply,Complex.neg_im,show (k j).im=0 from (hk j).1,neg_zero]
  have hF:histF2Diag step k=(histF2Diag step (-k)).map star:=by
    simpa only [neg_neg] using actualHistF2ReverseConj432 step (-k) hkn
  have hG:Matrix.diagonal (O.Ghat (-p))=(Matrix.diagonal (O.Ghat p)).map star:=
    actualHistDiagReverseConj432 _ _ (actualOldGhatReverseConj432 O
      (actualOrdinaryEvenSplitStep432 S step hEven hodd) p hOPos)
  have hR:Matrix.diagonal (histOneStepRemainder S step (-p))=
      (Matrix.diagonal (histOneStepRemainder S step p)).map star:=
    actualHistDiagReverseConj432 _ _ (actualOldOneStepRemainderReality432 S step hodd p hp hEven hPos hSafe)
  have hD:=actualOldHDeltaReality432 S step hodd p hp hEven hPos hOPos hSafe hH
  have hY:=actualOldY0Reality432 S step p hp hS hO
  have hFi:histF2InvDiag step (-k)=(histF2InvDiag step k).map star:=actualHistF2InvReverseConj432 step k (fun j=>(hk j).1)
  have h1:=actualHistD1ReverseConj432 p (fun j=>(hp j).1)
  have h1s:=actualHistD1StarReverseConj432 p (fun j=>(hp j).1)
  change (actualY0Regular S step (-p)/(step.L:ℂ)^4) • histF2Diag step (-histScale step.L (-p))+
    (actualHDelta S step (-p)*histF2InvDiag step (histScale step.L (-p))*histD1 (-p)*Matrix.diagonal (O.Ghat (-p))-
    actualRegularHsymbol S (histScale step.L (-p))*histF2InvDiag step (histScale step.L (-p))*histD1 (-p)*
      Matrix.diagonal (histOneStepRemainder S step (-p)))*histD1star (-p)=
    ((actualY0Regular S step p/(step.L:ℂ)^4) • histF2Diag step (-k)+
      (actualHDelta S step p*histF2InvDiag step k*histD1 p*Matrix.diagonal (O.Ghat p)-
      actualRegularHsymbol S k*histF2InvDiag step k*histD1 p*
        Matrix.diagonal (histOneStepRemainder S step p))*histD1star p).map star
  rw [actualHistScaleNeg432,neg_neg]
  change _ = _
  rw [hY,hD,hF,hFi,h1,h1s,hH,hG,hR]
  simp only [actualTMatMapAdd432,actualTMatMapSub432,actualTMatMapSmul432,
    actualMatrixConjMul432,star_div₀,star_pow,star_natCast]
  rfl

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldTPrincipalReality432
