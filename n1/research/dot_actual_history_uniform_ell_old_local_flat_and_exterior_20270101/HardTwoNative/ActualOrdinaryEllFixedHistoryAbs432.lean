import ActualEllContourCompactBound432
import ActualRegularHistoryComplexLocalSeam432
import ActualOrdinaryEllTubeToAbsolute432

/-! Fixed admitted history conclusion: literal original ell
absolute cover summability using actual regular physical seam,
actual modified metric, original positive spectral interval and
true contour integral. No uniform all-history assertion. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo

theorem actualOrdinaryEllAbsFromAdmittedHistory432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(row:ActualOrdinaryRowConstants)(hσ:0≤row.σfine)
    (hRoot:ActualEllStageRootInterval432 steps row):
    ActualOrdinaryEllCoverAbsSummable432 steps row:=by
  obtain ⟨u,hu,hup,_,hSeam⟩:=actualRegularHistoryAnalyticLocalSeam432 steps hL hκ
  obtain ⟨v,hv,hBox⟩:=actualEllContourCompactNonzero432 steps hL hκ row hσ
    (actualEllRealContourDetFromSpectral432 steps row hRoot)
  let w:=min u v/2
  let η:=w/2
  have hmin:0<min u v:=lt_min hu hv
  have hw:0<w:=by dsimp [w]; positivity
  have hη:0<η:=by dsimp [η]; positivity
  have hwv:w<v:=by dsimp [w]; linarith [min_le_right u v]
  have hwu:w<u:=by dsimp [w]; linarith [min_le_left u v]
  have hηw:η<w:=by dsimp [η]; linarith
  have hsub:actualHistoryComplexBox432 w⊆actualHistoryComplexBox432 v:=by
    intro p hp i
    exact ⟨lt_trans (hp i).1 (by linarith),lt_trans (hp i).2 hwv⟩
  obtain ⟨C,hC,hBound⟩:=actualEllContourFixedBound432 steps row hRoot.lowerPos hRoot.lowerUpper
    w v hw hwv hBox
  have hAnalytic:ActualEllPhysicalTubeAnalytic432 steps row w C:=by
    constructor
    · intro a b
      exact (actualEllSymbolDifferentiableOn432 steps row hRoot.lowerPos hRoot.lowerUpper
        v hBox a b).mono hsub
    · exact hBound
  have hPer:=actualEllPhysicalPeriodFromRegularLocalSeam432 steps row η u hη.le
    (hηw.trans hwu) hSeam
  exact actualOrdinaryEllAbsFromTube432 steps row η w C hη hηw hC hPer hAnalytic

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryEllAbsFromAdmittedHistory432
