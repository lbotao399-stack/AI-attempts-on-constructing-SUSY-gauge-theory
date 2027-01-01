import ActualHistoryUniformEllIntegrandBound432
import ActualModifiedHistoryMetricLocalSeam432
import ActualOrdinaryEllTubeToAbsolute432

/-! Terminal actual history-uniform ell analytic tube and hEll.
The common numerical width, Fourier height and cap depend only
on the admitted filter bound, stiffness lower bound, and chosen
row constants, before any ordinary width L or history depth. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Set

def actualHistUniformEllHeight432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  actualHistUniformContourWidth432 J κmin row/2

theorem actualDiagonalHistoryUniformEllTube432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row):
    0<actualHistUniformEllHeight432 J κmin row∧
    actualHistUniformEllHeight432 J κmin row<actualHistUniformContourWidth432 J κmin row∧
    0≤actualHistUniformEllCap432 J κmin row∧
    ActualEllPhysicalPeriod432 steps row (actualHistUniformEllHeight432 J κmin row)∧
    ActualEllPhysicalTubeAnalytic432 steps row (actualHistUniformContourWidth432 J κmin row)
      (actualHistUniformEllCap432 J κmin row):=by
  obtain ⟨hw,hw',hD⟩:=actualDiagonalHistoryUniformContourAnalyticSafe432 J steps hA hJ κmin hmin hκ row hRow 0
  obtain ⟨hM,hM',hdet⟩:=actualDiagonalHistoryUniformModifiedDetNonzero432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg
  have hH:=actualDiagonalHistoryUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ
  have hη:0<actualHistUniformEllHeight432 J κmin row:=by unfold actualHistUniformEllHeight432; linarith
  have hηw:actualHistUniformEllHeight432 J κmin row<actualHistUniformContourWidth432 J κmin row:=by
    unfold actualHistUniformEllHeight432; linarith
  have hC:0≤actualHistUniformEllCap432 J κmin row:=by
    unfold actualHistUniformEllCap432 actualHistUniformContourInvCap432
      actualHistUniformContourPointCap432 actualHistUniformContourDetLower432
    have hm:=hRow.rootPos
    have hU:=hm.trans_le hRow.rootOrdered
    positivity
  refine ⟨hη,hηw,hC,?_,?_⟩
  · apply actualEllPhysicalPeriodFromRegularLocalSeam432 steps row _ (actualHistUniformHWidth432 J κmin) hη.le
    · unfold actualHistUniformEllHeight432; linarith
    · exact hH.2.2.2
  · exact ⟨actualDiagonalHistoryUniformEllDifferentiable432 J steps hA hJ κmin hmin hκ row hRow,
      actualDiagonalHistoryUniformEllEntryBound432 J steps hA hJ κmin hmin hκ row hRow⟩

theorem actualDiagonalHistoryUniformEllCoverAbs432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row):
    ActualOrdinaryEllCoverAbsSummable432 steps row:=by
  obtain ⟨hη,hw,hC,hper,hA'⟩:=actualDiagonalHistoryUniformEllTube432 J steps hA hJ κmin hmin hκ row hRow
  exact actualOrdinaryEllAbsFromTube432 steps row _ _ _ hη hw hC hper hA'

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualDiagonalHistoryUniformEllTube432
#print axioms Step17Source.Occupied.Marked.actualDiagonalHistoryUniformEllCoverAbs432
