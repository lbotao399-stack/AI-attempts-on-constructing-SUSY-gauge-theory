import ActualOrdinaryA0RealHistorySafe432

/-! Actual ordinary stationarity at every real physical momentum
including harmonic. Both literal base histories treated separately. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

def ActualA0PhysicalStationary432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum):Prop:=
  let O:=actualOrdinaryPoleStep S step
  (∀l:HistAlias step.L,∀i j:Fin 4,
    let k:=histAliasMomentum step.L p l
    (step.L:ℂ)^4*(∑r:Fin 4,actualHistCurvatureK432 S k i r*
      actualRegularA0Alias S step p l r j)=
    histFilterStar step.L step.J k i*actualHistCurvatureK432 O p i j) ∧
  (∀i j:Fin 4,
    (∑l:HistAlias step.L,histFilter step.L step.J (histAliasMomentum step.L p l) i*
      actualRegularA0Alias S step p l i j)=
    (if i=j then 1 else 0)-(step.κ:ℂ)⁻¹*actualHistCurvatureK432 O p i j) ∧
  (∀j:Fin 4,(∑i:Fin 4,histQstar p i*actualHistCurvatureK432 O p i j)=0)

theorem actualA0PhysicalStationaryRealHistory432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hJ:0<step.J)(hκ:0<step.κ)
    (hNorm:PoleNormalizedAtZero S)(hPole:ActualHistoryRealPoleSafe432 S)
    (hPr:ActualHistoryPrincipalSafeRealCube432 S)
    (hPos:ActualHistoryPositiveSplitRealCube432 S)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    ActualA0PhysicalStationary432 S step p:=by
  by_cases hz:p=0
  · subst p
    exact actualRegularA0HarmonicPhysical432 S step hJ hNorm
  · have hpun:=actualHistoryRealCubePunctureOfNonzero432 p hp hz
    have hFine (l:HistAlias step.L):
        ActualA0PoleSafe432 S (histAliasMomentum step.L p l):=
      actualA0SafeFromActualRealHistory432 S hPole hPr hPos _
        (actualHistoryAliasRealCube432 step.L step.hL p hp l)
        (actualA0AliasPuncture432 step p hp hpun l)
    have hOut:ActualA0PoleSafe432 (actualOrdinaryPoleStep S step) p:=
      actualA0SafeFromActualRealHistory432 _
        (actualOrdinaryHistoryRealPoleSafe432 S step hPole)
        (actualOrdinaryHistoryPrincipalSafe432 S step hPr)
        (actualOrdinaryHistoryPositiveSplit432 S step hκ hPole hPos) p hp hpun
    exact actualA0PhysicalStationaryFromPole432 S step p hκ.ne' hFine hOut
      (pow_ne_zero _ (actualHistBoxPrincipalNonzero432 step.L step.hL p hp))
      (actualA0VregularNonzeroOfRealHistory432 S step hPole hPos p hp hpun)

/-- Original *ordinary-only* flagship: physical bare Wilson S starts
with a=b=1, s=Δ, R=0. There is no initial hard-two noise or alias. -/
theorem actualA0FlagshipBarePhysicalStationarity432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hκ:∀s∈steps,0<s.κ)(hκ':0<step.κ)(hJ:0<step.J)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    ActualA0PhysicalStationary432 (actualOrdinaryBareDiagonalHistory432 steps) step p:=
  actualA0PhysicalStationaryRealHistory432 _ step hJ hκ'
    (actualOrdinaryBareHistoryNormalized432 steps)
    (actualA0FoldRealPoleSafe432 steps _ actualOrdinaryBareRealPoleSafe432)
    (actualHistoryFoldPrincipalSafe432 steps _ actualA0BareBasePrincipalSafe432)
    (actualHistoryFoldPositiveSplit432 steps _ actualOrdinaryBareRealPoleSafe432
      actualA0BareBasePositiveSplit432 hκ) p hp

/-- Distinct original compound target after its actual hard-two split. -/
theorem actualA0HardTwoPhysicalStationarity432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hκ:∀s∈steps,0<s.κ)(hκ':0<step.κ)(hJ:0<step.J)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    ActualA0PhysicalStationary432 (actualDiagonalHistory steps) step p:=
  actualA0PhysicalStationaryRealHistory432 _ step hJ hκ'
    (actualDiagonalHistoryNormalized steps)
    (actualA0FoldRealPoleSafe432 steps _ actualHardHistoryRealPoleSafe432)
    (actualDiagonalHistoryPrincipalSafe432 steps)
    (actualDiagonalHistoryPositiveSplit432 steps hκ) p hp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualA0FlagshipBarePhysicalStationarity432
#print axioms Step17Source.Occupied.HardTwo.actualA0HardTwoPhysicalStationarity432
