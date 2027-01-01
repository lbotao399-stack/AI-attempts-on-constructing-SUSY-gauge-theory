import ActualOldNativeTUniformAnalytic432
import ActualOrdinaryCorrectedComplementDeficitDecomposition432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix Matrix.Norms.Elementwise
theorem actualOldFineComplementAnalytic432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w:ℝ)(hw:0<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)(l:HistAlias step.L):
    AnalyticAt ℂ (fun q=>actualOrdinaryFineComplement432 (actualOldDiagonalHistory432 steps) step q l) p:=by
  let S:=actualOldDiagonalHistory432 steps
  let k:=histAliasMomentum step.L p l
  have hwi:w≤actualOldHistUniformHWidth432 J κmin:=(hwU.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hk:k∈actualHistoryComplexBox432 (actualOldHistUniformHWidth432 J κmin):=
    actualOldNativeThinBoxMono432 w _ hwi _ (actualOldNativeAliasThinBox432 step.L hOdd w hw p hp l)
  have hH:AnalyticAt ℂ (actualRegularHsymbol S) k:=
    (actualOldDiagonalHistoryUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ).2.2.1 k hk
  have hdet:(actualRegularHsymbol S k).det≠0:=
    actualOldDiagonalHistoryUniformRegularDetNonzero432 J steps hA hJ κmin hmin hκ k hk
  have hHI:=actualHistoryMatrixInvAnalyticAt432 (actualRegularHsymbol S) k hH hdet
  have hAlias:=actualHistAliasAnalyticAt432 step.L l p
  have hE:AnalyticAt ℂ (fun q=>histDnext 2 (histAliasMomentum step.L q l)) p:=
    by simpa only [Function.comp_def] using (actualHistDnextAnalyticAt432 2 k).comp hAlias
  have hI:AnalyticAt ℂ (fun q=>(actualRegularHsymbol S (histAliasMomentum step.L q l))⁻¹) p:=
    by simpa only [Function.comp_def] using hHI.comp hAlias
  have hT:=actualOldNativeTUniformAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w hw hwU p hp l
  exact actualHistoryMatrixMulAnalyticAt432 _ _ p (actualHistoryMatrixMulAnalyticAt432 _ _ p hE hI) hT
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementAnalytic432
