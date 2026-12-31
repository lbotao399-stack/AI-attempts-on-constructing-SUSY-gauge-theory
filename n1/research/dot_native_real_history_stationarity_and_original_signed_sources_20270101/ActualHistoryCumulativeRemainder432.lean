import ActualHistoryCumulativeNoiseRoster432

/-! Exact cumulative regular remainder on the actual real
punctured domain. The right-hand side contains no principal
meromorphic denominator, so it is the pole-free analytic
candidate on the actual numerical complex cube. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualHistCovStateBaseFold432 (steps:List ActualOrdinaryHistoryStep)
    (C:ActualHistCumulativeCovState432):
    (steps.foldl actualHistCovStateAppend432 C).base=
      steps.foldl actualHistAppendCumulative432 C.base:=by
  induction steps generalizing C with
  | nil=>rfl
  | cons s steps ih=>exact ih _

theorem actualDiagonalHistoryCovStateBase432 (steps:List ActualOrdinaryHistoryStep):
    (steps.foldl actualHistCovStateAppend432 actualHistCovStateEmpty432).base=
      actualHistCumulative432 steps:=
  actualHistCovStateBaseFold432 steps actualHistCovStateEmpty432

theorem actualHistGmerSplit432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hs:S.s p≠0)(i:Fin 4):
    S.Gmer p i=S.a p i/S.s p+S.rem p i:=by
  unfold ActualDiagonalPoleSplit.Gmer ActualDiagonalPoleSplit.Ghat
  field_simp [hs] <;> ring

def actualHistCumulativeNonprincipalPull432 (C:ActualHistCumulative432)
    (hC:0<C.width)(G:HistMomentum→Fin 4→ℂ)(p:HistMomentum)(i:Fin 4):ℂ:=
  (∑l∈Finset.univ.erase (histPrincipalAlias C.width hC),
    let k:=histAliasMomentum C.width p l
    actualHistCumulativeFilter432 C k i*
      actualHistCumulativeFilter432 C (-k) i*G k i)/(C.width:ℂ)^4

theorem actualHistCumulativePullSplit432 (C:ActualHistCumulative432)
    (hC:0<C.width)(G:HistMomentum→Fin 4→ℂ)(p:HistMomentum)(i:Fin 4):
    actualHistCumulativePull432 C G p i=
      actualHistCumulativeNonprincipalPull432 C hC G p i+
      actualHistCumulativeFilter432 C (histScale C.width p) i*
        actualHistCumulativeFilter432 C (-histScale C.width p) i*
          G (histScale C.width p) i/(C.width:ℂ)^4:=by
  unfold actualHistCumulativePull432 actualHistCumulativeNonprincipalPull432
  rw [←Finset.sum_erase_add (s:=Finset.univ)
    (f:=fun l:HistAlias C.width=>let k:=histAliasMomentum C.width p l
      actualHistCumulativeFilter432 C k i*actualHistCumulativeFilter432 C (-k) i*G k i)
    (Finset.mem_univ (histPrincipalAlias C.width hC))]
  simp [histAliasPrincipalMomentum,add_div] <;> ring

/-- Actual surviving regular principal propagation from hard2,
whose fifteen nonprincipal fine terms remain in base.rem. -/
def actualHistCumulativePrincipalRemainder432 (C:ActualHistCumulative432)
    (p:HistMomentum)(i:Fin 4):ℂ:=
  actualHistCumulativeFilter432 C (histScale C.width p) i*
    actualHistCumulativeFilter432 C (-histScale C.width p) i*
      actualHardTwoPoleSplit.rem (histScale C.width p) i/(C.width:ℂ)^4

theorem actualHistCumulativePrincipalPole432
    (S:ActualDiagonalPoleSplit)(C:ActualHistCumulative432)
    (h:ActualHistCumulativePrincipal432 actualHardTwoPoleSplit S C)
    (p:HistMomentum)(hp:ActualHistoryRealPuncture432 p)(i:Fin 4):
    actualHistCumulativeFilter432 C (histScale C.width p) i*
      actualHistCumulativeFilter432 C (-histScale C.width p) i*
        actualHardTwoPoleSplit.Gmer (histScale C.width p) i/(C.width:ℂ)^4=
      S.a p i/S.s p+actualHistCumulativePrincipalRemainder432 C p i:=by
  have hs:=actualHardHistoryRealPoleSafe432 _
    (actualHistoryScalePuncture432 C.width h.pos p hp)
  have hCn:(C.width:ℂ)≠0:=by exact_mod_cast h.pos.ne'
  have hneg:-histScale C.width p=histScale C.width (-p):=by
    funext j; simp [histScale] <;> ring
  rw [actualHistGmerSplit432 actualHardTwoPoleSplit _ hs i,h.a,h.s]
  unfold actualHistCumulativePrincipalRemainder432 actualHistCumulativeFilter432
  rw [hneg]
  field_simp [hs,hCn] <;> ring

/-- Exact actual regular remainder with cumulative ordinary
nonprincipal hard-base pull and every literal noise endpoint. -/
theorem actualDiagonalHistoryCumulativeRemainder432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀s∈steps,s.L%2=1)
    (hκ:∀s∈steps,0<s.κ)
    (p:HistMomentum)(hp:ActualHistoryRealPuncture432 p)(i:Fin 4):
    let C:=steps.foldl actualHistCovStateAppend432 actualHistCovStateEmpty432
    let hC:0<C.base.width:=by
      rw [actualDiagonalHistoryCovStateBase432]
      exact (actualDiagonalHistoryCumulativePrincipal432 steps).pos
    (actualDiagonalHistory steps).rem p i=
      actualHistCumulativeNonprincipalPull432 C.base hC actualHardTwoPoleSplit.Gmer p i+
      actualHistCumulativePrincipalRemainder432 C.base p i+
      actualHistNoiseValue432 C.noise p i:=by
  dsimp only
  let C:=steps.foldl actualHistCovStateAppend432 actualHistCovStateEmpty432
  let S:=actualDiagonalHistory steps
  have h:ActualHistCumulativePrincipal432 actualHardTwoPoleSplit S C.base:=by
    dsimp [S,C]
    rw [actualDiagonalHistoryCovStateBase432]
    exact actualDiagonalHistoryCumulativePrincipal432 steps
  have hG:=actualDiagonalHistoryCumulativeCovariance432 steps hL hκ p hp i
  change S.Gmer p i=C.value actualHardTwoPoleSplit.Gmer p i at hG
  rw [ActualHistCumulativeCovState432.value,
    actualHistCumulativePullSplit432 C.base h.pos,
    actualHistCumulativePrincipalPole432 S C.base h p hp i] at hG
  have hSafe:S.s p≠0:=by
    rw [h.s]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h.pos.ne'))
      (actualHardHistoryRealPoleSafe432 _ (actualHistoryScalePuncture432 _ h.pos p hp))
  rw [actualHistGmerSplit432 S p hSafe i] at hG
  change S.rem p i=
    actualHistCumulativeNonprincipalPull432 C.base h.pos actualHardTwoPoleSplit.Gmer p i+
      actualHistCumulativePrincipalRemainder432 C.base p i+
      actualHistNoiseValue432 C.noise p i
  linear_combination hG

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryCumulativeRemainder432
