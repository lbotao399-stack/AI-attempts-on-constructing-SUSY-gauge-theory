import ActualOrdinaryA0RealPhysicalStationarity432
import ActualHistoryPoleAnalytic432

/-! Actual analytic regular A0 entries at a fixed real physical
history. This removes the apparent singularity at p=0 using
the literal regular source, not meromorphic continuation by fiat. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualA0MeanGhatAnalyticAt432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (h:ActualHistoryPoleAnalyticAt432 S p):
    AnalyticAt ℂ (histMeanGhat S) p:=by
  unfold histMeanGhat
  apply AnalyticAt.div_const
  refine Finset.analyticAt_fun_sum _ ?_
  intro i _
  exact actualHistoryGhatAnalyticAt432 S p h i

theorem actualA0MeanGmerAnalyticAt432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (h:ActualHistoryPoleAnalyticAt432 S p)(hs:S.s p≠0):
    AnalyticAt ℂ (histMeanGmer S) p:=by
  unfold histMeanGmer
  apply AnalyticAt.div_const
  refine Finset.analyticAt_fun_sum _ ?_
  intro i _
  exact actualHistoryGmerAnalyticAt432 S p h hs i

theorem actualA0ShAnalyticAt432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hA:∀l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      ActualHistoryPoleAnalyticAt432 S (histAliasMomentum step.L p l))
    (hD:∀l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      S.s (histAliasMomentum step.L p l)≠0):
    AnalyticAt ℂ (histSh S step) p:=by
  unfold histSh
  refine Finset.analyticAt_fun_sum _ ?_
  intro l hl
  let k:=histAliasMomentum step.L p l
  have hk:=actualHistAliasAnalyticAt432 step.L l p
  exact ((((actualHistBoxAnalyticAt432 step.L k).comp hk).pow step.J).mul
    ((AnalyticAt.comp (g:=histBox step.L) (f:=fun q=> -histAliasMomentum step.L q l) (actualHistBoxAnalyticAt432 step.L (-k)) hk.neg).pow step.J)).mul
      (AnalyticAt.comp (g:=histMeanGmer S) (f:=fun q=>histAliasMomentum step.L q l) (actualA0MeanGmerAnalyticAt432 S k (hA l hl) (hD l hl)) hk)

theorem actualA0OneStepRAnalyticAt432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(i:Fin 4)
    (hA:∀l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      ActualHistoryPoleAnalyticAt432 S (histAliasMomentum step.L p l))
    (hD:∀l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      S.s (histAliasMomentum step.L p l)≠0):
    AnalyticAt ℂ (fun q=>histOneStepRemainder S step q i) p:=by
  unfold histOneStepRemainder
  apply AnalyticAt.add _ analyticAt_const
  apply AnalyticAt.div_const
  refine Finset.analyticAt_fun_sum _ ?_
  intro l hl
  let k:=histAliasMomentum step.L p l
  have hk:=actualHistAliasAnalyticAt432 step.L l p
  exact (((actualHistFilterAnalyticAt432 step.L step.J i k).comp hk).mul
    ((actualHistFilterStarAnalyticAt432 step.L step.J i k).comp hk)).mul
    ((actualHistoryGmerAnalyticAt432 S k (hA l hl) (hD l hl) i).comp hk)

theorem actualA0VregularAnalyticAt432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (h0:ActualHistoryPoleAnalyticAt432 S (histScale step.L p))
    (hA:∀l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      ActualHistoryPoleAnalyticAt432 S (histAliasMomentum step.L p l))
    (hD:∀l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      S.s (histAliasMomentum step.L p l)≠0):
    AnalyticAt ℂ (histVregular S step) p:=by
  let k:=histScale step.L p
  have hk:=actualHistScaleAnalyticAt432 step.L p
  have hO:=actualOrdinaryPoleStepAnalyticAt432 S step p h0 hA hD
  unfold histVregular
  apply AnalyticAt.add
  · exact ((((actualHistBoxAnalyticAt432 step.L k).comp hk).pow step.J).mul
      ((AnalyticAt.comp (g:=histBox step.L) (f:=fun q=> -histScale step.L q) (actualHistBoxAnalyticAt432 step.L (-k)) hk.neg).pow step.J)).mul
      (AnalyticAt.comp (g:=histMeanGhat S) (f:=histScale step.L) (actualA0MeanGhatAnalyticAt432 S k h0) hk)
  · exact (hO.s.mul (actualA0ShAnalyticAt432 S step p hA hD)).div_const

/-- At the true harmonic point v=1; all nonprincipal denominators
of Sh remain genuine nonzero pole values. -/
theorem actualA0VregularAtZero432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(h:PoleNormalizedAtZero S):
    histVregular S step 0=1:=by
  have hk:histScale step.L 0=0:=by funext i; simp [histScale]
  have ho:=actualOrdinaryPoleNormalized S step h
  have hg:∀i,S.Ghat 0 i=1:=by
    intro i
    simp [ActualDiagonalPoleSplit.Ghat,h.hs,h.ha i]
  simp [histVregular,hk,histLocalBoxPower,histBox_zero step.L step.hL,
    histMeanGhat,hg,ho.hs]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualA0VregularAnalyticAt432
#print axioms Step17Source.Occupied.HardTwo.actualA0VregularAtZero432
