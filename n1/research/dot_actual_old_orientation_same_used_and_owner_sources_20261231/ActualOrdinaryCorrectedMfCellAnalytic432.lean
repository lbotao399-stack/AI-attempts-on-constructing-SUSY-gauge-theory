import ActualOrdinaryMfCellRootCap432

/-! Actual finite mixed cell symbol analytic assembly, preserving
literal residue and actual T alias. This is separate from the
physical alias seam and pointwise T numerical envelope. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix

theorem actualOrdinaryCorrectedMfAnalyticAt432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)(l:HistAlias step.L)
    (hJ:AnalyticAt ℂ (actualJSymbol S row.σfine row.cdfine row.fineRoot)
      (histAliasMomentum step.L p l))
    (hK:AnalyticAt ℂ (actualModifiedHinv S row.σfine)
      (histAliasMomentum step.L p l))
    (hT:AnalyticAt ℂ (fun q=>actualRegularTAlias S step q l) p)
    (hJo:AnalyticAt ℂ
      (actualJSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot) (-p)):
    AnalyticAt ℂ (fun q=>actualOrdinaryMf S step row q l) p:=by
  let O:=actualOrdinaryPoleStep S step
  have hDual:AnalyticAt ℂ
      (actualComplexSymbolDual (actualJSymbol O row.σout row.cdout row.outRoot)) p:=by
    apply analyticAt_pi_iff.mpr
    intro i
    apply analyticAt_pi_iff.mpr
    intro j
    exact ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp hJo) j)) i).comp analyticAt_id.neg
  have hk:=actualHistAliasAnalyticAt432 step.L l p
  unfold actualOrdinaryMf
  exact actualHistoryMatrixMulAnalyticAt432 _ _ p
    (actualHistoryMatrixMulAnalyticAt432 _ _ p
      (actualHistoryMatrixMulAnalyticAt432 _ _ p (hJ.comp hk) (hK.comp hk)) hT) hDual

theorem actualOrdinaryMfCellAnalyticAt432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (r:LiftVector)(p:HistMomentum)
    (hMf:∀l,AnalyticAt ℂ (fun q=>actualOrdinaryMf S step row q l) p):
    AnalyticAt ℂ (actualOrdinaryMfCell S step row r) p:=by
  unfold actualOrdinaryMfCell
  apply analyticAt_fun_sum
  intro l _
  apply actualHistMatrixSmulAnalyticAt432 _ _ p _ (hMf l)
  apply Complex.analyticAt_exp.comp
  apply analyticAt_const.mul
  apply analyticAt_fun_sum
  intro i _
  exact (((actualHistCoordAnalyticAt432 i (histAliasMomentum step.L p l)).comp
    (actualHistAliasAnalyticAt432 step.L l p))).mul analyticAt_const

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryMfCellAnalyticAt432
