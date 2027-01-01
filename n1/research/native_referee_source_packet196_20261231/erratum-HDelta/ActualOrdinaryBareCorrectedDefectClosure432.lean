import ActualOrdinaryCorrectedDefectSharp432
import ActualOrdinaryBareUniformModifiedInv432

/-! Literal old Wilson-start actual Fstar doubly closed at every real
admitted ordinary momentum, after corrected T. Discharges metric
units from actual positive inherited bare histories; no arbitrary
T/A0/H/defect premise. Source candidate, no native replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualOrdinaryBareCorrectedDefectClosure432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)(hodd:∀s∈steps,s.L%2=1)
    (hL':1<step.L)(hκ':0<step.κ)(hodd':step.L%2=1)(hJ:0<step.J)
    (hσf:0≤row.σfine)(hσo:0≤row.σout)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    let S:=actualOrdinaryBareDiagonalHistory432 steps
    actualOrdinaryFstar S step row p*histD1 p=0 ∧
      histD1star p*actualOrdinaryFstar S step row p=0:=by
  let S:=actualOrdinaryBareDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  have hs:actualOrdinaryBareDiagonalHistory432 (steps++[step])=O:=by
    unfold S O actualOrdinaryBareDiagonalHistory432
    rw [List.foldl_append]
    rfl
  have hLa:∀s∈steps++[step],1<s.L:=by
    intro s hs
    rcases List.mem_append.mp hs with h|h
    · exact hL s h
    · have he:s=step:=by simpa using h
      simpa [he] using hL'
  have hκa:∀s∈steps++[step],0<s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with h|h
    · exact hκ s h
    · have he:s=step:=by simpa using h
      simpa [he] using hκ'
  have hE:ActualHistoryEvenSplit432 S:=
    actualHistoryEvenSplitFold432 _ steps actualOrdinaryBareEvenSplit432 hodd
  have hRight (q:HistMomentum)(hq:ActualHistoryRealCube432 q):
      actualOrdinaryFstar S step row q*histD1 q=0:=by
    have ht:=actualOrdinaryBareCorrectedTRealTransfer432 steps step hκ hκ' hJ q hq
    have htr:=actualOrdinaryBareCorrectedTRealTransfer432 steps step hκ hκ' hJ (-q)
      (actualHistoryRealCubeNeg432 q hq)
    have ha:=actualA0FlagshipBarePhysicalStationarity432 steps step hκ hκ' hJ q hq
    have hH (l:HistAlias step.L):IsUnit (actualRegularHsymbol S (histAliasMomentum step.L q l)):=
      (actualOrdinaryBareHPosDefReal432 steps hL hκ _
        (actualHistoryAliasRealCube432 step.L step.hL q hq l)).isUnit
    have hK (l:HistAlias step.L):IsUnit (actualModifiedHinv S row.σfine (histAliasMomentum step.L q l)):=
      (actualBareModifiedHistoryHinvPosDefReal432 steps hL hκ row.σfine hσf _
        (actualHistoryAliasRealCube432 step.L step.hL q hq l)).isUnit
    have hHo:IsUnit (actualRegularHsymbol O q):=by
      rw [←hs]
      exact (actualOrdinaryBareHPosDefReal432 (steps++[step]) hLa hκa q hq).isUnit
    have hKo:IsUnit (actualModifiedHinv O row.σout q):=by
      rw [←hs]
      exact (actualBareModifiedHistoryHinvPosDefReal432 (steps++[step]) hLa hκa row.σout hσo q hq).isUnit
    exact (actualCorrectedZstarAndFstarRightZero432 S step row hodd' q ht htr ha hH hK hHo hKo).2
  exact ⟨hRight p hp,
    actualCorrectedFstarLeftFromRight432 S step row hE hodd' p
      (hRight (-p) (actualHistoryRealCubeNeg432 p hp))⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryBareCorrectedDefectClosure432
