import ActualOldUniformEllIntegrandBound432
import ActualOldScalarCoverRebind432

/-! True actual old Wilson-start literal ell physical coefficient
with before-L uniform exponential price on the uncut lift cover.
This is the same coefficient used by the old registered physical
same-level ell rows; no contour choice per lifted route. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set

def actualOldLiteralEllCoeff432 (steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(z:LiftVector)(a b:HistTwo):ℝ:=
  actualPhysicalFourierCoefficient (restrictActualRealMomentum
    (actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot)) z a b

theorem actualOldUniformEllCover432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row):
    let w:=actualOldHistUniformContourWidth432 J κmin row
    let C:=actualOldHistUniformEllCap432 J κmin row
    0<w∧0≤C∧ (∀z:LiftVector,∀a b:HistTwo,
      |actualOldLiteralEllCoeff432 steps row z a b|≤
        C*Real.exp (-(w/2)*(actualOrdinaryEllCoverLength432 z:ℝ)))∧
      (∀a b:HistTwo,Summable (fun z:LiftVector=>|actualOldLiteralEllCoeff432 steps row z a b|)):=by
  dsimp only
  let w:=actualOldHistUniformContourWidth432 J κmin row
  let C:=actualOldHistUniformEllCap432 J κmin row
  obtain ⟨hw,hw',hD⟩:=actualOldDiagonalHistoryUniformContourAnalyticSafe432 J steps hA hJ κmin hmin hκ row hRow 0
  obtain ⟨hv,hv',hM⟩:=actualOldDiagonalHistoryUniformModifiedDetNonzero432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg
  obtain ⟨hu,hu',hH⟩:=actualOldDiagonalHistoryUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  have hMetric:=actualOldDiagonalHistoryUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ
  have hwPos:0<w:=hw
  have hC:0≤C:=by
    unfold C actualOldHistUniformEllCap432 actualOldHistUniformContourInvCap432
      actualOldHistUniformContourPointCap432 actualOldHistUniformContourDetLower432
    have hm:=hRow.rootPos
    have hU:=hm.trans_le hRow.rootOrdered
    positivity
  have hSmall:∀p∈actualHistoryComplexBox432 w,p∈actualHistoryComplexBox432 (actualOldHistUniformHWidth432 J κmin):=by
    intro p hp i
    exact ⟨(hp i).1.trans_le (by dsimp [w] at *; linarith),(hp i).2.trans_le (by dsimp [w] at *; linarith)⟩
  have hSeam (a b:HistTwo):ActualPhysicalScalarLocalSeam432
      (fun p=>actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p a b) w:=by
    intro p i hp hq
    exact congrArg (fun X:Matrix HistTwo HistTwo ℂ=>X a b)
      (actualEllSymbolSeamFromRegular432 (actualOldDiagonalHistory432 steps) row.σfine row.cdfine
        row.fineRoot p (Pi.single i 1) (hMetric.2.2.2 p i (hSmall p hp) (hSmall _ hq)))
  have hB (a b:HistTwo):∀p∈actualHistoryComplexBox432 w,
      ‖actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p a b‖≤C:=
    fun p hp=>actualOldDiagonalHistoryUniformEllEntryBound432 J steps hA hJ κmin hmin hκ row hRow p hp a b
  have hη:0<w/2:=by positivity
  have hηw:w/2<w:=by linarith
  refine ⟨hw,hC,?_,?_⟩
  · intro z a b
    unfold actualOldLiteralEllCoeff432 actualPhysicalFourierCoefficient restrictActualRealMomentum
    exact actualPhysicalScalarDecayFromBox432 (fun p=>actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p a b) (w/2) w C hη hηw hC
      (actualOldDiagonalHistoryUniformEllDifferentiable432 J steps hA hJ κmin hmin hκ row hRow a b)
      (hSeam a b) (hB a b) z
  · intro a b
    unfold actualOldLiteralEllCoeff432 actualPhysicalFourierCoefficient restrictActualRealMomentum
    exact actualPhysicalScalarCoverAbsFromBox432 (fun p=>actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p a b) (w/2) w C hη hηw hC
      (actualOldDiagonalHistoryUniformEllDifferentiable432 J steps hA hJ κmin hmin hκ row hRow a b)
      (hSeam a b) (hB a b)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldUniformEllCover432
