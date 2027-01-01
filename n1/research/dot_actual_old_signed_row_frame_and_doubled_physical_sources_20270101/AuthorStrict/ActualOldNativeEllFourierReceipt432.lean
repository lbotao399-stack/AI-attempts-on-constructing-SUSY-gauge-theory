import ActualOldFourierReceiptFromUniformBox432
import ActualOldUniformEllWeightedCover432
import ActualOldEllRealityJDual432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix
theorem actualOldNativeEllFourierReceipt432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row):
    ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot)):=by
  let S:=actualOldDiagonalHistory432 steps
  let w:=actualOldHistUniformContourWidth432 J κmin row
  let C:=actualOldHistUniformEllCap432 J κmin row
  obtain ⟨hw,hC,_,_⟩:=actualOldUniformEllCover432 J steps hA hJ κmin hmin hκ row hRow
  have hMetric:=actualOldDiagonalHistoryUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ
  obtain ⟨hw',hw'',hDet⟩:=actualOldDiagonalHistoryUniformContourAnalyticSafe432 J steps hA hJ κmin hmin hκ row hRow 0
  obtain ⟨hv,hv',hM⟩:=actualOldDiagonalHistoryUniformModifiedDetNonzero432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg
  obtain ⟨hu,hu',hH⟩:=actualOldDiagonalHistoryUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  have hSmall:∀p∈actualHistoryComplexBox432 w,p∈actualHistoryComplexBox432 (actualOldHistUniformHWidth432 J κmin):=by
    intro p hp i
    exact ⟨(hp i).1.trans_le (by dsimp [w] at *;linarith),(hp i).2.trans_le (by dsimp [w] at *;linarith)⟩
  apply actualOldFourierReceiptFromUniformBox432 _ w C hw hC
  · exact actualOldDiagonalHistoryUniformEllDifferentiable432 J steps hA hJ κmin hmin hκ row hRow
  · intro i j p a hp hq
    exact congrArg (fun M:Matrix HistTwo HistTwo ℂ=>M i j)
      (actualEllSymbolSeamFromRegular432 S row.σfine row.cdfine row.fineRoot p (Pi.single a 1)
        (hMetric.2.2.2 p a (hSmall p hp) (hSmall _ hq)))
  · exact fun p hp i j=>actualOldDiagonalHistoryUniformEllEntryBound432 J steps hA hJ κmin hmin hκ row hRow p hp i j
  · intro p hp i j
    have hpN:ActualHistoryNumericalCube432 p:=fun a=>⟨(hp a).2.trans (by linarith),by simp [(hp a).1]⟩
    exact congrArg (fun M:Matrix HistTwo HistTwo ℂ=>M i j)
      (actualOldDiagonalHistoryEllReality432 J steps hA hJ κmin hmin hκ row hRow p
        (actualOldNumericalRealCompact432 p hpN (fun a=>(hp a).1)))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeEllFourierReceipt432
