import ActualOrdinaryA0RegularFactorsAnalytic432
import ActualModifiedHistoryMetricAnalytic432
import Mathlib.Tactic

/-! Holomorphic literal corrected T factors. The inputs name only
actual pole/metric quantities and actual nonprincipal safe domains;
no analytic T assumption. This is a fixed-point source used on the
admitted uniform strip. Source-only. -/
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise

theorem actualHistF2EntryAnalyticAt432 (step:ActualOrdinaryHistoryStep)
    (I:HistFace 2)(p:HistMomentum):
    AnalyticAt ℂ (fun q=>histF2Entry step q I) p:=by
  unfold histF2Entry histLocalBoxPower
  apply AnalyticAt.mul ((actualHistBoxAnalyticAt432 step.L p).pow step.J)
  apply Finset.analyticAt_fun_prod
  all_goals (intro i _; exact actualHistLineAnalyticAt432 step.L i p)

theorem actualHistDiagonalAnalyticAt432 {K:Type}[Fintype K][DecidableEq K]
    (f:HistMomentum→K→ℂ)(p:HistMomentum)
    (hf:∀i,AnalyticAt ℂ (fun q=>f q i) p):
    AnalyticAt ℂ (fun q=>Matrix.diagonal (f q)) p:=by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  by_cases h:i=j
  · subst j; simpa using hf i
  · simpa [Matrix.diagonal_apply_ne _ h] using
      (analyticAt_const:AnalyticAt ℂ (fun _:HistMomentum=>(0:ℂ)) p)

theorem actualHistD1AnalyticAt432 (p:HistMomentum):AnalyticAt ℂ histD1 p:=by
  apply analyticAt_pi_iff.mpr
  intro I
  apply analyticAt_pi_iff.mpr
  intro j
  unfold histD1
  apply Finset.analyticAt_fun_sum
  intro a _
  by_cases h:I.val.erase a={j}
  · simp only [h,if_true]
    exact analyticAt_const.mul (actualHistQAnalyticAt432 a p)
  · simpa [h] using (analyticAt_const:AnalyticAt ℂ (fun _:HistMomentum=>(0:ℂ)) p)

theorem actualHistD1starAnalyticAt432 (p:HistMomentum):AnalyticAt ℂ histD1star p:=by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  exact ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp
      (actualHistD1AnalyticAt432 (-p))) j)) i).comp analyticAt_id.neg

theorem actualHistOneStepNumeratorAnalyticAt432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(i:Fin 4)
    (hA:ActualHistoryPoleAnalyticAt432 S (histScale step.L p)):
    AnalyticAt ℂ (fun q=>histOneStepNumerator S step q i) p:=by
  unfold histOneStepNumerator
  let k:=histScale step.L p
  have hk:=actualHistScaleAnalyticAt432 step.L p
  exact ((((actualHistFilterAnalyticAt432 step.L step.J i k).comp hk).mul
    ((actualHistFilterStarAnalyticAt432 step.L step.J i k).comp hk)).mul
      ((actualHistoryGhatAnalyticAt432 S k hA i).comp hk)).div_const

/-- This is the corrected incoming-H Hdelta, not the stale outgoing-H
symbol. Every denominator is the actual outgoing Ghat. -/
theorem actualHistCorrectedHDeltaAnalyticAt432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (h0:ActualHistoryPoleAnalyticAt432 S (histScale step.L p))
    (hA:∀l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      ActualHistoryPoleAnalyticAt432 S (histAliasMomentum step.L p l))
    (hD:∀l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      S.s (histAliasMomentum step.L p l)≠0)
    (hH:AnalyticAt ℂ (actualRegularHsymbol S) (histScale step.L p))
    (hG:∀i,(actualOrdinaryPoleStep S step).Ghat p i≠0):
    AnalyticAt ℂ (actualHDelta S step) p:=by
  let O:=actualOrdinaryPoleStep S step
  have hOA:=actualOrdinaryPoleStepAnalyticAt432 S step p h0 hA hD
  apply actualHistDiagonalAnalyticAt432
  intro I
  unfold actualHDeltaEntry
  apply AnalyticAt.mul
  · have hentry:=((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp hH) I)) I).comp (actualHistScaleAnalyticAt432 step.L p)
    convert hentry using 1 <;> first | rfl | simp [Function.comp_apply,actualRegularHsymbol,Matrix.diagonal_apply_eq]
    all_goals (funext q; rfl)
  · apply Finset.analyticAt_fun_sum
    intro i _
    apply Finset.analyticAt_fun_sum
    intro j _
    by_cases h:i<j
    · simp only [h,if_true]
      exact (((actualA0OneStepRAnalyticAt432 S step p i hA hD).mul
          (actualHistoryGhatAnalyticAt432 O p hOA j)).add
        ((actualHistOneStepNumeratorAnalyticAt432 S step p i h0).mul
          (actualA0OneStepRAnalyticAt432 S step p j hA hD))).div
        ((actualHistoryGhatAnalyticAt432 O p hOA i).mul
          (actualHistoryGhatAnalyticAt432 O p hOA j)) (mul_ne_zero (hG i) (hG j))
    · simp only [h,if_false]; exact analyticAt_const

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistCorrectedHDeltaAnalyticAt432
