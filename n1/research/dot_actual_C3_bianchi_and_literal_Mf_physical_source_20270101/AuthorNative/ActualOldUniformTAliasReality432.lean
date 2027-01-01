import ActualOldTPrincipalRealityRetry432
import ActualOldTNonprincipalRealityRetry3_432
import ActualOldAdjacentFineAliasJGram432

/-! Every true actual old ordinary alias, including principal
harmonic, conjugates under the actual odd negative alias. All
necessary scalar reality facts come from the SAME stored bare
history and genuine next step, not fitted T. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix ComplexOrder MatrixOrder

theorem actualOldRegularHReality432
    (steps:List ActualOrdinaryHistoryStep)(hOdd:∀s∈steps,s.L%2=1)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    actualRegularHsymbol (actualOldDiagonalHistory432 steps) (-p)=
      (actualRegularHsymbol (actualOldDiagonalHistory432 steps) p).map star∧
    actualRegularHscalar (actualOldDiagonalHistory432 steps) (-p)=
      star (actualRegularHscalar (actualOldDiagonalHistory432 steps) p):=by
  let S:=actualOldDiagonalHistory432 steps
  have hEven:ActualHistoryEvenSplit432 S:=actualHistoryEvenSplitFold432 actualOldBarePoleSplit432 steps
    (by exact actualOrdinaryBareEvenSplit432) hOdd
  constructor
  · rw [actualHistoryEvenRegularH432 S hEven]
    exact (actualOldHistoryRegularDiagonalReal432 steps hL hκ p hp).symm
  · rw [actualHistHscalarEven432 S hEven]
    obtain ⟨x,hx,he⟩:=actualOldDiagonalHistoryHscalarPositive432 steps hL hκ p hp
    rw [he]; simp

theorem actualOldUniformTAliasReality432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hOdd:step.L%2=1)(hL:3≤step.L)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκ':κmin≤step.κ)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p)(hr:∀i,(p i).im=0)
    (l:HistAlias step.L):
    actualRegularTAliasDual (actualOldDiagonalHistory432 steps) step p l=
      (actualRegularTAlias (actualOldDiagonalHistory432 steps) step p l)ᴴ:=by
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let k:=histAliasMomentum step.L p l
  have hLs:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hOdds:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
  have hκs:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  have hEven:ActualHistoryEvenSplit432 S:=
    actualHistoryEvenSplitFold432 actualOldBarePoleSplit432 steps actualOrdinaryBareEvenSplit432 hOdds
  have hPos:=actualOldHistoryPositiveSplit432 steps hκs
  have hReal:=actualHistoryRealCompactInsideCube432 _ (actualOldNumericalRealCompact432 p hp hr)
  have hSafe:∀l:HistAlias step.L,l≠histPrincipalAlias step.L step.hL→S.s (histAliasMomentum step.L p l)≠0:=
    fun l hl=>actualOldCumulativeNextNonprincipalSafe432 steps hOdds step hOdd p hp l hl
  have hκNew:∀s∈steps++[step],0<s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκs s hs
    · have he:s=step:=by simpa using hs
      subst s
      exact hmin.trans_le hκ'
  have hLNew:∀s∈steps++[step],1<s.L:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hLs s hs
    · have he:s=step:=by simpa using hs
      subst s
      omega
  have hOddNew:∀s∈steps++[step],s.L%2=1:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hOdds s hs
    · have he:s=step:=by simpa using hs
      subst s
      exact hOdd
  have hOPos:=actualOldHistoryPositiveSplit432 (steps++[step]) hκNew p hReal
  have hOR:=actualOldRegularHReality432 (steps++[step]) hOddNew hLNew hκNew p hReal
  rw [actualOldHistorySnoc432] at hOPos hOR
  have hNE:actualOrdinaryNegativeAlias step l=histPrincipalAlias step.L step.hL ↔ l=histPrincipalAlias step.L step.hL:=by
    constructor
    · intro h
      apply (actualOrdinaryNegativeAliasEquiv432 step).injective
      exact h.trans (actualOrdinaryNegativeAliasPrincipal432 step hOdd).symm
    · intro h
      rw [h,actualOrdinaryNegativeAliasPrincipal432 step hOdd]
  have hT:actualRegularTAlias S step (-p) (actualOrdinaryNegativeAlias step l)=
      (actualRegularTAlias S step p l).map star:=by
    by_cases hl:l=histPrincipalAlias step.L step.hL
    · have hR:=actualOldRegularHReality432 steps hOdds hLs hκs (histScale step.L p)
        (actualHistoryRealCubeScale432 step.L step.hL p hReal)
      simp only [actualRegularTAlias,hl,actualOrdinaryNegativeAliasPrincipal432 step hOdd,if_pos rfl]
      exact actualOldTPrincipalReality432 S step hOdd p hReal hEven hPos hOPos hSafe hR.1 hR.2 hOR.2
    · have hR:=actualOldRegularHReality432 steps hOdds hLs hκs k
        (actualHistoryAliasRealCube432 step.L step.hL p hReal l)
      simp only [actualRegularTAlias,hl,if_false,not_false_eq_true,show actualOrdinaryNegativeAlias step l≠histPrincipalAlias step.L step.hL from fun h=>hl (hNE.mp h)]
      exact actualOldTNonprincipalReality432 S step hOdd p l hReal hEven hPos hOPos (hSafe l hl) hR.1 hOR.1 hR.2 hOR.2
  unfold actualRegularTAliasDual
  rw [hT]
  rfl

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldUniformTAliasReality432
