import ActualDiagonalHistoryRealMetric432
import ActualOrdinaryPositiveRowsSymbol432

/-! Original single-grid overlap gauge history starts at Wilson
bare s=Δ, a=1, b=1, R=0, NOT the target hard-two prefix.
Reuse the actual ordinary physical diagonal recursion itself.
All finite analytic/real positivity/seam source properties of
this bare initial carrier feed the identical ordinary steps.
No independent effective covariance or physical mass shift. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualOldBarePoleSplit432:ActualDiagonalPoleSplit where
  s:=histDelta
  b:=fun _=>1
  a:=fun _ _=>1
  rem:=fun _ _=>0

def actualOldDiagonalHistory432 (steps:List ActualOrdinaryHistoryStep):ActualDiagonalPoleSplit:=
  steps.foldl actualOrdinaryPoleStep actualOldBarePoleSplit432

/-- Actual original Wilson bare regular gauge metric on all two
form coordinates, including harmonic zero. -/
theorem actualOldBareRegularH432 (p:HistMomentum):
    actualRegularHsymbol actualOldBarePoleSplit432 p=1:=by
  ext i j
  by_cases hij:i=j <;>
    simp [actualRegularHsymbol,actualRegularHentry,actualRegularHscalar,
      ActualDiagonalPoleSplit.Ghat,actualOldBarePoleSplit432,Matrix.diagonal_apply,
      Matrix.one_apply,hij]

theorem actualOldBareCovariance432 (p:HistMomentum)(i:Fin 4):
    actualOldBarePoleSplit432.Gmer p i=1/histDelta p:=by
  simp [actualOldBarePoleSplit432,ActualDiagonalPoleSplit.Gmer,ActualDiagonalPoleSplit.Ghat]

theorem actualOldBareNormalized432: PoleNormalizedAtZero actualOldBarePoleSplit432:=by
  constructor
  · simp [actualOldBarePoleSplit432,histDelta,histQ,histQstar]
  · rfl
  · intro i; rfl

theorem actualOldBareRealPoleSafe432:ActualHistoryRealPoleSafe432 actualOldBarePoleSplit432:=by
  intro p hp
  exact actualHistoryDeltaNonzero432 p hp

theorem actualOldBareRealSeam432:ActualHistoryRealUnitSeam432 actualOldBarePoleSplit432:=by
  intro p hp axis i
  simp [actualOldBareCovariance432,actualHistDeltaPeriod432]

theorem actualOldBareAnalyticRealCube432:
    ActualHistoryPoleAnalyticRealCube432 actualOldBarePoleSplit432:=by
  intro p hp
  constructor
  · exact actualHistDeltaAnalyticAt432 p
  · exact analyticAt_const
  · intro i; exact analyticAt_const
  · intro i; exact analyticAt_const

theorem actualOldBarePrincipalSafe432:
    ActualHistoryPrincipalSafeRealCube432 actualOldBarePoleSplit432:=by
  intro p hp
  constructor
  · norm_num [actualOldBarePoleSplit432]
  · constructor
    · intro i
      norm_num [actualOldBarePoleSplit432]
    · simp [ActualRegularHistoryPrincipalChainAt432,actualOldBarePoleSplit432,histDelta]

theorem actualOldBarePositiveSplit432:
    ActualHistoryPositiveSplitRealCube432 actualOldBarePoleSplit432:=by
  intro p hp
  constructor
  · exact actualHistDeltaNN432 p (fun i=>(hp i).1)
  · intro i
    exact ⟨1,by norm_num,by rfl⟩
  · intro i
    exact ⟨0,by norm_num,by rfl⟩

theorem actualOldHistoryNormalized432 (steps:List ActualOrdinaryHistoryStep):
    PoleNormalizedAtZero (actualOldDiagonalHistory432 steps):=
  actualOrdinaryFoldNormalized steps actualOldBarePoleSplit432 actualOldBareNormalized432

theorem actualOldHistoryRealSeam432 (steps:List ActualOrdinaryHistoryStep)
    (hL:∀step∈steps,1<step.L):
    ActualHistoryRealPoleSafe432 (actualOldDiagonalHistory432 steps)∧
      ActualHistoryRealUnitSeam432 (actualOldDiagonalHistory432 steps):=
  actualHistoryFoldRealSeam432 steps actualOldBarePoleSplit432
    actualOldBareRealPoleSafe432 actualOldBareRealSeam432 hL

theorem actualOldHistoryAnalyticRealCube432 (steps:List ActualOrdinaryHistoryStep):
    ActualHistoryPoleAnalyticRealCube432 (actualOldDiagonalHistory432 steps):=
  actualHistoryFoldAnalyticRealCube432 steps actualOldBarePoleSplit432
    actualOldBareRealPoleSafe432 actualOldBareAnalyticRealCube432

theorem actualOldHistoryPrincipalSafe432 (steps:List ActualOrdinaryHistoryStep):
    ActualHistoryPrincipalSafeRealCube432 (actualOldDiagonalHistory432 steps):=
  actualHistoryFoldPrincipalSafe432 steps actualOldBarePoleSplit432
    actualOldBarePrincipalSafe432

theorem actualOldHistoryPositiveSplit432 (steps:List ActualOrdinaryHistoryStep)
    (hκ:∀step∈steps,0<step.κ):
    ActualHistoryPositiveSplitRealCube432 (actualOldDiagonalHistory432 steps):=
  actualHistoryFoldPositiveSplit432 steps actualOldBarePoleSplit432
    actualOldBareRealPoleSafe432 actualOldBarePositiveSplit432 hκ

/-- Literal old principal/regular one-step row uses the actual
incoming old gauge history, not a hard2 total block or old fixed4
spin filter. -/
def actualOldOrdinaryEllSymbol432 (steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(p:HistMomentum):Matrix HistTwo HistTwo ℂ:=
  actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBareRegularH432
#print axioms Step17Source.Occupied.HardTwo.actualOldHistoryAnalyticRealCube432
