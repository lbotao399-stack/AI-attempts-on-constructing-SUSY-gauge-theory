import ActualHistoryCumulativeRemainder432

/-! Flagship ordinary-only physical bare Wilson history. Unlike
the hard-two compound, the initial g_i=1/Δ has no other aliases
or injected noise. Reuse the same exact ordinary fold. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualOrdinaryBarePoleSplit432:ActualDiagonalPoleSplit where
  s:=histDelta
  b:=fun _=>1
  a:=fun _ _=>1
  rem:=fun _ _=>0

def actualOrdinaryBareDiagonalHistory432 (steps:List ActualOrdinaryHistoryStep):ActualDiagonalPoleSplit:=
  steps.foldl actualOrdinaryPoleStep actualOrdinaryBarePoleSplit432

theorem actualOrdinaryBareGhat432 (p:HistMomentum)(i:Fin 4):
    actualOrdinaryBarePoleSplit432.Ghat p i=1:=by
  simp [ActualDiagonalPoleSplit.Ghat,actualOrdinaryBarePoleSplit432]

theorem actualOrdinaryBareGmer432 (p:HistMomentum)(i:Fin 4):
    actualOrdinaryBarePoleSplit432.Gmer p i=1/histDelta p:=by
  simp [ActualDiagonalPoleSplit.Gmer,ActualDiagonalPoleSplit.Ghat,actualOrdinaryBarePoleSplit432]

theorem actualOrdinaryBareRegularH432 (p:HistMomentum):
    actualRegularHsymbol actualOrdinaryBarePoleSplit432 p=1:=by
  ext I J
  by_cases h:I=J <;>
    simp [actualRegularHsymbol,actualRegularHentry,actualRegularHscalar,
      actualOrdinaryBarePoleSplit432,ActualDiagonalPoleSplit.Ghat,Matrix.diagonal_apply,
      Matrix.one_apply,h]

theorem actualOrdinaryBarePoleNormalized432:
    PoleNormalizedAtZero actualOrdinaryBarePoleSplit432:=by
  constructor
  · simp [actualOrdinaryBarePoleSplit432,histDelta,histQ,histQstar]
  · rfl
  · intro i; rfl

theorem actualOrdinaryBareHistoryNormalized432 (steps:List ActualOrdinaryHistoryStep):
    PoleNormalizedAtZero (actualOrdinaryBareDiagonalHistory432 steps):=
  actualOrdinaryFoldNormalized steps _ actualOrdinaryBarePoleNormalized432

theorem actualOrdinaryBareRealPoleSafe432:
    ActualHistoryRealPoleSafe432 actualOrdinaryBarePoleSplit432:=
  actualHistoryDeltaNonzero432

theorem actualOrdinaryBareRealUnitSeam432:
    ActualHistoryRealUnitSeam432 actualOrdinaryBarePoleSplit432:=by
  intro p hp axis i
  rw [actualOrdinaryBareGmer432,actualOrdinaryBareGmer432]
  congr 1
  unfold histDelta histQstar
  apply Finset.sum_congr rfl
  intro j _
  rw [actualHistQPeriod432,actualHistoryNegTranslate432,actualHistQPeriod432]

theorem actualOrdinaryBareCumulativePrincipal432 (steps:List ActualOrdinaryHistoryStep):
    ActualHistCumulativePrincipal432 actualOrdinaryBarePoleSplit432
      (actualOrdinaryBareDiagonalHistory432 steps) (actualHistCumulative432 steps):=
  actualHistCumulativePrincipalFold432 steps _ _ _
    (actualHistCumulativePrincipalEmpty432 actualOrdinaryBarePoleSplit432)

theorem actualOrdinaryBareCumulativeCovariance432 (steps:List ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (p:HistMomentum)(hp:ActualHistoryRealPuncture432 p)(i:Fin 4):
    (actualOrdinaryBareDiagonalHistory432 steps).Gmer p i=
      (steps.foldl actualHistCovStateAppend432 actualHistCovStateEmpty432).value
        actualOrdinaryBarePoleSplit432.Gmer p i:=by
  apply actualHistCovFoldValue432 steps actualOrdinaryBarePoleSplit432
    actualOrdinaryBarePoleSplit432 actualHistCovStateEmpty432
  · constructor
    · decide
    · simp [actualHistCovStateEmpty432]
  · exact actualOrdinaryBareRealPoleSafe432
  · intro q hq j
    simp [ActualHistCumulativeCovState432.value,actualHistCovStateEmpty432,
      actualHistEmptyPull432,actualHistNoiseValue432]
  · exact hL
  · exact hκ
  · exact hp

/-- Remove the principal pole: the bare regular remainder is zero,
so only the true ordinary nonprincipal aliases and one noise
endpoint per actual soft step survive. -/
theorem actualOrdinaryBareCumulativeRemainder432 (steps:List ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (p:HistMomentum)(hp:ActualHistoryRealPuncture432 p)(i:Fin 4):
    let C:=steps.foldl actualHistCovStateAppend432 actualHistCovStateEmpty432
    let hC:0<C.base.width:=by
      rw [actualDiagonalHistoryCovStateBase432]
      exact (actualOrdinaryBareCumulativePrincipal432 steps).pos
    (actualOrdinaryBareDiagonalHistory432 steps).rem p i=
      actualHistCumulativeNonprincipalPull432 C.base hC actualOrdinaryBarePoleSplit432.Gmer p i+
      actualHistNoiseValue432 C.noise p i:=by
  dsimp only
  let C:=steps.foldl actualHistCovStateAppend432 actualHistCovStateEmpty432
  let S:=actualOrdinaryBareDiagonalHistory432 steps
  have h:ActualHistCumulativePrincipal432 actualOrdinaryBarePoleSplit432 S C.base:=by
    dsimp [S,C]
    rw [actualDiagonalHistoryCovStateBase432]
    exact actualOrdinaryBareCumulativePrincipal432 steps
  have hG:=actualOrdinaryBareCumulativeCovariance432 steps hL hκ p hp i
  change S.Gmer p i=C.value actualOrdinaryBarePoleSplit432.Gmer p i at hG
  have hBase:=actualOrdinaryBareRealPoleSafe432 _ (actualHistoryScalePuncture432 _ h.pos p hp)
  have hSafe:S.s p≠0:=by
    rw [h.s]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h.pos.ne')) hBase
  have hP:actualHistCumulativeFilter432 C.base (histScale C.base.width p) i*
      actualHistCumulativeFilter432 C.base (-histScale C.base.width p) i*
      actualOrdinaryBarePoleSplit432.Gmer (histScale C.base.width p) i/(C.base.width:ℂ)^4=
      S.a p i/S.s p:=by
    have hCn:(C.base.width:ℂ)≠0:=by exact_mod_cast h.pos.ne'
    have hneg:-histScale C.base.width p=histScale C.base.width (-p):=by
      funext j; simp [histScale] <;> ring
    rw [actualOrdinaryBareGmer432,h.a,h.s]
    unfold actualHistCumulativeFilter432
    rw [hneg]
    simp only [actualOrdinaryBarePoleSplit432,mul_one]
    field_simp [hBase,hCn] <;> ring
  rw [ActualHistCumulativeCovState432.value,
    actualHistCumulativePullSplit432 C.base h.pos,hP,actualHistGmerSplit432 S p hSafe i] at hG
  change S.rem p i=actualHistCumulativeNonprincipalPull432 C.base h.pos actualOrdinaryBarePoleSplit432.Gmer p i+
    actualHistNoiseValue432 C.noise p i
  linear_combination hG

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryBareRegularH432
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryBareCumulativeRemainder432
