import ActualOldAnalyticMinQProtectedMeasurable432
import ActualOldRegisteredSixPhysicalEnergiesMeasurable432
import B7ActualOldAnalyticShortSixRow432

/-! Original analytic short six rows evaluated on the genuine
measurable extension of the analytic predictor. No RAW clipped
row equality needed: direct base cd*r²/2, full fine/coarse e
and full unmasked output pull. Actual fixed copied M/N remain
the same. Finite algebra of their original physical fields. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap ActualFiniteSU2OverlapU01 ActualPhysicalRowPriceBinding851
  ActualSixPhysicalRows851 ActualEnergyOccurrence851
open MeasureTheory Set
open scoped BigOperators Matrix
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]
variable {n m:ℕ}[NeZero n][NeZero m]
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
variable (c:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (U Ubar:Z→Config n)(V Q:Z→Config m)(R:ℕ)
variable (hU:Measurable U)(hB:Measurable Ubar)(hV:Measurable V)(hQ:Measurable Q)
local notation "D" => fun z=>(registeredOrdinaryInput S step c v (U z) (Ubar z) (V z) (Q z) R).eval
local notation "F" => RegisteredFace n
local notation "B" => RegisteredBond m
local notation "C" => RegisteredFace m
local notation "K" => RegisteredComplement m

include hB hV in
theorem actualOldRegisteredAnalyticPullMeasurable432(p:InputRow F B):
    Measurable (fun z=>actualOldAnalyticPull432 (D z) p):=by
  unfold actualOldAnalyticPull432 Matrix.mulVec dotProduct
  exact Finset.measurable_sum _ (fun q _=>
    (actualOldRegisteredMEntryMeasurable432 S step c v U Ubar V Q R hB hV p q).mul
      (actualOldRegisteredCoarseCoordMeasurable432 S step c v U Ubar V Q R hV q))

include hV in
theorem actualOldRegisteredAnalyticComplMeasurable432(k:K):
    Measurable (fun z=>actualOldAnalyticCompl432 (D z) k):=by
  unfold actualOldAnalyticCompl432 Matrix.mulVec dotProduct
  exact Finset.measurable_sum _ (fun q _=>
    (actualOldRegisteredNEntryMeasurable432 S step c v U Ubar V Q R hV k q).mul
      (actualOldRegisteredCoarseCoordMeasurable432 S step c v U Ubar V Q R hV q))

include hU hB hV hQ in
theorem actualOldRegisteredAnalyticRawMeasurable432(p:RawRow F B C K):
    Measurable (fun z=>actualOldAnalyticRawValue432 (D z) p):=by
  have hf:=actualOldRegisteredFineCoordMeasurable432 S step c v U Ubar V Q R hU
  have hc:=actualOldRegisteredCoarseCoordMeasurable432 S step c v U Ubar V Q R hV
  have hn:=actualOldRegisteredNoiseCoordMeasurable432 S step c v U Ubar V Q R hV hQ
  have hp:=actualOldRegisteredAnalyticPullMeasurable432 S step c v U Ubar V Q R hB hV
  have hN:=actualOldRegisteredAnalyticComplMeasurable432 S step c v U Ubar V Q R hV
  have hr:=actualOldRegisteredFineChordMeasurable432 S step c v U Ubar V Q R hU
  have hrc:=actualOldRegisteredCoarseChordMeasurable432 S step c v U Ubar V Q R hV
  have hnb:=actualOldRegisteredNoiseBaseMeasurable432 S step c v U Ubar V Q R hV hQ
  have hM:=actualOldRegisteredMEntryMeasurable432 S step c v U Ubar V Q R hB hV
  have he:=actualOldRegisteredEAllMeasurable432 S step c v U Ubar V Q R hU hV hQ
  have hd:=actualOldRegisteredDefectMatrixMeasurable432 S step c v U Ubar V Q R hB hV
  rcases p with p|b|q|q|k|q
  · unfold actualOldAnalyticRawValue432 actualOldAnalyticFineBase432
    exact (((measurable_const.mul ((hr p).pow 2)).div_const _).add
      ((Finset.measurable_sum _ (fun c _=>(hf (p,1,c)).pow 2)).div_const _)).sub
      (Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _
        (fun c _=>(hp (.inl (p,i,c))).mul (hf (p,i,c))))) |>.add
      ((Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _
        (fun c _=>(hp (.inl (p,i,c))).pow 2))).div_const _)
  · unfold actualOldAnalyticRawValue432
    exact ((hnb b).sub (Finset.measurable_sum _
      (fun c _=>(hp (.inr (b,c))).mul (hn (b,c))))).add
      ((Finset.measurable_sum _ (fun c _=>(hp (.inr (b,c))).pow 2)).div_const _)
  · unfold actualOldAnalyticRawValue432 actualOldAnalyticCoarseBase432
    exact ((Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _
      (fun c _=>(hc (q,i,c)).mul (hc (q,i,c))))).sub
      ((Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _
        (fun c _=>(hc (q,i,c)).pow 2))).div_const _)).sub
      (((measurable_const.mul ((hrc q).pow 2)).div_const _).add
        ((Finset.measurable_sum _ (fun c _=>(hc (q,1,c)).pow 2)).div_const _))
  · unfold actualOldAnalyticRawValue432 Matrix.mulVec dotProduct
    simp only [Matrix.transpose_apply]
    exact Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _ (fun c _=>
      (hc (q,i,c)).mul ((Finset.measurable_sum _ (fun p _=>
        (hM p (q,i,c)).mul (he p))).sub (hc (q,i,c)))))
  · exact ((hN k).pow 2).div_const _
  · unfold actualOldAnalyticRawValue432 Matrix.mulVec dotProduct
    exact (Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _ (fun c _=>
      (hc (q,i,c)).mul (Finset.measurable_sum _ (fun p _=>
        (hd (q,i,c) p).mul (hc p)))))).div_const _

end
end Step17Source.Occupied.HardTwo
