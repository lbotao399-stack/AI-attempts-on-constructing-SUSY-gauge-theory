import ActualOrdinaryCorrectedDefectSharp432
import ActualModifiedHistoryMetricRealPositive432
import ActualOrdinaryCorrectedTRealTransfer432
import ActualOrdinaryA0RealPhysicalStationarity432

/-! Actual FIRST soft step, incoming actualHardTwoPoleSplit, not
old Wilson bare start. Literal corrected T/A0 physical identities
and true hard-inherited H/modified metric positivity. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualFirstHardIncomingCorrectedDefectClosure432
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hL:1<step.L)(hκ:0<step.κ)(hodd:step.L%2=1)(hJ:0<step.J)
    (hσf:0≤row.σfine)(hσo:0≤row.σout)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    actualOrdinaryFstar actualHardTwoPoleSplit step row p*histD1 p=0 ∧
      histD1star p*actualOrdinaryFstar actualHardTwoPoleSplit step row p=0:=by
  let S:=actualHardTwoPoleSplit
  let O:=actualOrdinaryPoleStep S step
  have hS:actualDiagonalHistory []=S:=rfl
  have hO:actualDiagonalHistory [step]=O:=rfl
  have hL0:∀s∈([]:List ActualOrdinaryHistoryStep),1<s.L:=by simp
  have hκ0:∀s∈([]:List ActualOrdinaryHistoryStep),0<s.κ:=by simp
  have hL1:∀s∈[step],1<s.L:=by
    intro s hs;have he:s=step:=by simpa using hs
    simpa [he] using hL
  have hκ1:∀s∈[step],0<s.κ:=by
    intro s hs;have he:s=step:=by simpa using hs
    simpa [he] using hκ
  have hRight (q:HistMomentum)(hq:ActualHistoryRealCube432 q):
      actualOrdinaryFstar S step row q*histD1 q=0:=by
    have ht:ActualOrdinaryCorrectedTTransferAt432 S step q:=by
      rw [←hS]
      exact actualOrdinaryHardTwoCorrectedTRealTransfer432 [] step hκ0 hκ hJ q hq
    have htr:ActualOrdinaryCorrectedTTransferAt432 S step (-q):=by
      rw [←hS]
      exact actualOrdinaryHardTwoCorrectedTRealTransfer432 [] step hκ0 hκ hJ (-q)
        (actualHistoryRealCubeNeg432 q hq)
    have ha:ActualA0PhysicalStationary432 S step q:=by
      rw [←hS]
      exact actualA0HardTwoPhysicalStationarity432 [] step hκ0 hκ hJ q hq
    have hH (l:HistAlias step.L):IsUnit (actualRegularHsymbol S (histAliasMomentum step.L q l)):=by
      rw [←hS]
      exact (actualDiagonalHistoryHPosDefReal432 [] hL0 hκ0 _
        (actualHistoryAliasRealCube432 step.L step.hL q hq l)).isUnit
    have hK (l:HistAlias step.L):IsUnit (actualModifiedHinv S row.σfine (histAliasMomentum step.L q l)):=by
      rw [←hS]
      exact (actualModifiedHistoryHinvPosDefReal432 [] hL0 hκ0 row.σfine hσf _
        (actualHistoryAliasRealCube432 step.L step.hL q hq l)).isUnit
    have hHo:IsUnit (actualRegularHsymbol O q):=by
      rw [←hO]
      exact (actualDiagonalHistoryHPosDefReal432 [step] hL1 hκ1 q hq).isUnit
    have hKo:IsUnit (actualModifiedHinv O row.σout q):=by
      rw [←hO]
      exact (actualModifiedHistoryHinvPosDefReal432 [step] hL1 hκ1 row.σout hσo q hq).isUnit
    exact (actualCorrectedZstarAndFstarRightZero432 S step row hodd q ht htr ha hH hK hHo hKo).2
  exact ⟨hRight p hp,actualCorrectedFstarLeftFromRight432 S step row
    actualHardTwoEvenSplit432 hodd p (hRight (-p) (actualHistoryRealCubeNeg432 p hp))⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstHardIncomingCorrectedDefectClosure432
