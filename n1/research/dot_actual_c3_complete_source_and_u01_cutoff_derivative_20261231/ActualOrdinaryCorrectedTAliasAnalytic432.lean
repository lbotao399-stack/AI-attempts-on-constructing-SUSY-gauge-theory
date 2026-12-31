import ActualOrdinaryCorrectedTFactorsAnalytic432

/-! Actual T regular source uses only analytic ordinary cumulative
data, principal nonzero filters, nonprincipal genuine poles.
The corrected incoming Hdelta is used by definition. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualHistMatrixSmulAnalyticAt432 {K R:Type}[Fintype K][Fintype R]
    (f:HistMomentum→ℂ)(M:HistMomentum→Matrix K R ℂ)(p:HistMomentum)
    (hf:AnalyticAt ℂ f p)(hM:AnalyticAt ℂ M p):
    AnalyticAt ℂ (fun q=>f q • M q) p:=by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  exact hf.mul ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp hM) i)) j)

theorem actualHistF2DiagAnalyticAt432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum):
    AnalyticAt ℂ (histF2Diag step) p:=
  actualHistDiagonalAnalyticAt432 _ p (fun I=>actualHistF2EntryAnalyticAt432 step I p)

theorem actualHistF2InvDiagAnalyticAt432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (h:∀I,histF2Entry step p I≠0):
    AnalyticAt ℂ (histF2InvDiag step) p:=
  actualHistDiagonalAnalyticAt432 _ p
    (fun I=>(actualHistF2EntryAnalyticAt432 step I p).inv (h I))

theorem actualHistF1DiagAnalyticAt432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum):
    AnalyticAt ℂ (histF1Diag step) p:=
  actualHistDiagonalAnalyticAt432 _ p (fun i=>actualHistFilterAnalyticAt432 step.L step.J i p)

theorem actualHistCorrectedTPrincipalAnalyticAt432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (h0:ActualHistoryPoleAnalyticAt432 S (histScale step.L p))
    (hA:∀l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      ActualHistoryPoleAnalyticAt432 S (histAliasMomentum step.L p l))
    (hD:∀l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      S.s (histAliasMomentum step.L p l)≠0)
    (hH:AnalyticAt ℂ (actualRegularHsymbol S) (histScale step.L p))
    (hh:AnalyticAt ℂ (actualRegularHscalar S) (histScale step.L p))
    (hh0:actualRegularHscalar S (histScale step.L p)≠0)
    (hho:AnalyticAt ℂ (actualRegularHscalar (actualOrdinaryPoleStep S step)) p)
    (hG:∀i,(actualOrdinaryPoleStep S step).Ghat p i≠0)
    (hf:∀I,histF2Entry step (histScale step.L p) I≠0):
    AnalyticAt ℂ (actualTPrincipalSymbol S step) p:=by
  let k:=histScale step.L p
  let O:=actualOrdinaryPoleStep S step
  have hk:=actualHistScaleAnalyticAt432 step.L p
  have hOA:=actualOrdinaryPoleStepAnalyticAt432 S step p h0 hA hD
  have hDelta:=actualHistCorrectedHDeltaAnalyticAt432 S step p h0 hA hD hH hG
  have hInv:AnalyticAt ℂ (fun q=>histF2InvDiag step (histScale step.L q)) p:=
    (actualHistF2InvDiagAnalyticAt432 step k hf).comp hk
  have hDm:=actualHistD1AnalyticAt432 p
  have hDsharp:=actualHistD1starAnalyticAt432 p
  have hGm:=actualHistDiagonalAnalyticAt432 (fun q=>O.Ghat q) p
    (fun i=>actualHistoryGhatAnalyticAt432 O p hOA i)
  have hRm:=actualHistDiagonalAnalyticAt432 (fun q i=>histOneStepRemainder S step q i) p
    (fun i=>actualA0OneStepRAnalyticAt432 S step p i hA hD)
  have hY:AnalyticAt ℂ (actualY0Regular S step) p:=by
    unfold actualY0Regular histLocalBoxPower
    exact ((((actualHistBoxAnalyticAt432 step.L k).comp hk).pow step.J).mul
      (((actualHistBoxAnalyticAt432 step.L (-k)).comp hk.neg).pow step.J)).mul hho |>.div
        (hh.comp hk) hh0
  unfold actualTPrincipalSymbol
  apply AnalyticAt.add
  · exact actualHistMatrixSmulAnalyticAt432 _ _ p (hY.div_const _)
      ((actualHistF2DiagAnalyticAt432 step (-k)).comp hk.neg)
  · apply actualHistoryMatrixMulAnalyticAt432 _ _ p _ hDsharp
    apply AnalyticAt.sub
    · apply actualHistoryMatrixMulAnalyticAt432 _ _ p _ hGm
      exact actualHistoryMatrixMulAnalyticAt432 _ _ p
        (actualHistoryMatrixMulAnalyticAt432 _ _ p hDelta hInv) hDm
    · apply actualHistoryMatrixMulAnalyticAt432 _ _ p _ hRm
      exact actualHistoryMatrixMulAnalyticAt432 _ _ p
        (actualHistoryMatrixMulAnalyticAt432 _ _ p (hH.comp hk) hInv) hDm

theorem actualHistCorrectedTNonprincipalAnalyticAt432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (hkA:ActualHistoryPoleAnalyticAt432 S (histAliasMomentum step.L p l))
    (hkD:S.s (histAliasMomentum step.L p l)≠0)
    (hoA:ActualHistoryPoleAnalyticAt432 (actualOrdinaryPoleStep S step) p)
    (hH:AnalyticAt ℂ (actualRegularHsymbol S) (histAliasMomentum step.L p l))
    (hh:AnalyticAt ℂ (actualRegularHscalar S) (histAliasMomentum step.L p l))
    (hh0:actualRegularHscalar S (histAliasMomentum step.L p l)≠0)
    (hHo:AnalyticAt ℂ (actualRegularHsymbol (actualOrdinaryPoleStep S step)) p)
    (hho:AnalyticAt ℂ (actualRegularHscalar (actualOrdinaryPoleStep S step)) p):
    AnalyticAt ℂ (fun q=>actualTNonprincipalSymbol S step q l) p:=by
  let k:=histAliasMomentum step.L p l
  let O:=actualOrdinaryPoleStep S step
  have hk:=actualHistAliasAnalyticAt432 step.L l p
  have hG:=actualHistDiagonalAnalyticAt432 (fun q=>S.Gmer (histAliasMomentum step.L q l)) p
    (fun i=>(actualHistoryGmerAnalyticAt432 S k hkA hkD i).comp hk)
  have hF1:AnalyticAt ℂ (fun q=>histF1Diag step (-(histAliasMomentum step.L q l))) p:=
    (actualHistF1DiagAnalyticAt432 step (-k)).comp hk.neg
  have hDm:=actualHistD1AnalyticAt432 p
  have hDsharp:=actualHistD1starAnalyticAt432 p
  have hGm:=actualHistDiagonalAnalyticAt432 (fun q=>O.Ghat q) p
    (fun i=>actualHistoryGhatAnalyticAt432 O p hoA i)
  have hl:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have hcoef:AnalyticAt ℂ (fun q=>histLocalBoxPower step (histAliasMomentum step.L q l)*
    histLocalBoxPower step (-(histAliasMomentum step.L q l))/
      ((step.L:ℂ)^8*(S.s (histAliasMomentum step.L q l)^2*
        actualRegularHscalar S (histAliasMomentum step.L q l)))) p:=by
    unfold histLocalBoxPower
    apply AnalyticAt.div
    · exact (((actualHistBoxAnalyticAt432 step.L k).comp hk).pow step.J).mul
        (((actualHistBoxAnalyticAt432 step.L (-k)).comp hk.neg).pow step.J)
    · exact analyticAt_const.mul ((((hkA.s.comp hk).pow 2)).mul (hh.comp hk))
    · exact mul_ne_zero (pow_ne_zero _ hl) (mul_ne_zero (pow_ne_zero _ hkD) hh0)
  unfold actualTNonprincipalSymbol
  apply AnalyticAt.add
  · apply actualHistMatrixSmulAnalyticAt432 _ _ p analyticAt_const
    apply actualHistoryMatrixMulAnalyticAt432 _ _ p _ hDsharp
    apply actualHistoryMatrixMulAnalyticAt432 _ _ p _ hF1
    apply actualHistoryMatrixMulAnalyticAt432 _ _ p _ hG
    exact actualHistoryMatrixMulAnalyticAt432 _ _ p (hH.comp hk)
      ((actualHistD1AnalyticAt432 k).comp hk)
  · apply actualHistMatrixSmulAnalyticAt432 _ _ p hcoef
    apply actualHistoryMatrixMulAnalyticAt432 _ _ p
      ((actualHistF2DiagAnalyticAt432 step (-k)).comp hk.neg)
    apply AnalyticAt.sub
    · exact actualHistMatrixSmulAnalyticAt432 _ _ p ((hoA.s.pow 2).mul hho) analyticAt_const
    · apply actualHistMatrixSmulAnalyticAt432 _ _ p (hoA.s.mul hho)
      apply actualHistoryMatrixMulAnalyticAt432 _ _ p _ hDsharp
      apply actualHistoryMatrixMulAnalyticAt432 _ _ p _ hGm
      exact actualHistoryMatrixMulAnalyticAt432 _ _ p hHo hDm

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistCorrectedTPrincipalAnalyticAt432
#print axioms Step17Source.Occupied.HardTwo.actualHistCorrectedTNonprincipalAnalyticAt432
