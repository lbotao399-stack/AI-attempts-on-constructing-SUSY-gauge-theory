import ActualOldRegisteredAnalyticRawPredictorReads432

/-! Direct actual registered ordinary short analytical exponent.
The actual two Q callbacks differ only in unused values:
measurable Q extension agrees with original analytic Q on
the row's own complete registered predictor read list where
outer is nonzero. No raw clipped row equality. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap ActualFiniteSU2OverlapU01 ActualPhysicalRowPriceBinding851
  ActualSixPhysicalRows851 ActualEnergyOccurrence851
open MeasureTheory Set
open scoped BigOperators Matrix
noncomputable section
variable {Z H:Type*}[MeasurableSpace Z][Fintype H]
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "F"=>RegisteredFace n
local notation "B"=>RegisteredBond m
local notation "C"=>RegisteredFace m
local notation "K"=>RegisteredComplement m
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
variable (c:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (U Ubar:Z→H→Config n)(V Qext Qg:Z→H→Config m)(R:ℕ)
variable (hU:∀h,Measurable (fun z=>U z h))(hB:∀h,Measurable (fun z=>Ubar z h))
variable (hV:∀h,Measurable (fun z=>V z h))(hQ:∀h,Measurable (fun z=>Qext z h))
local notation "Dext"=> fun z h=>(registeredOrdinaryInput S step c v
  (U z h) (Ubar z h) (V z h) (Qext z h) R).eval
local notation "Dg"=> fun z h=>(registeredOrdinaryInput S step c v
  (U z h) (Ubar z h) (V z h) (Qg z h) R).eval
variable (pot:H→C→Finset B)(w:H→ℝ)(selected:H→InputRow F B→Bool)
variable (cur:Z→H→InputRow F B→ℝ)(hcur:∀h a,Measurable (fun z=>cur z h a))
variable (hpot:∀z h q b a i d,b∉pot h q→(Dg z h).M (.inr (b,a)) (q,i,d)=0)

include hU hB hV hQ hcur hpot in
theorem actualOldProtectedRegisteredAnalyticExponentMeasurable432
    (β:ℂ)(outer:Z→ℝ)(ho:Measurable outer)
    (h:H)(p:RawRow F B C K)
    (hRead:∀z,outer z≠0→∀b∈actualOldAnalyticRawPredictorReads432 (pot h) p,
      Qg z h b=Qext z h b):
    Measurable (fun z=>if outer z=0 then 0 else
      actualOldShortAnalyticGroupedExponent432 (Dg z) w selected (cur z) β (outer z) h p):=by
  have hr:∀h p,Measurable (fun z=>actualOldAnalyticRawValue432 (Dext z h) p):=fun h p=>
    actualOldRegisteredAnalyticRawMeasurable432 S step c v
      (fun z=>U z h) (fun z=>Ubar z h) (fun z=>V z h) (fun z=>Qext z h) R
      (hU h) (hB h) (hV h) (hQ h) p
  apply actualOldProtectedShortAnalyticExponentMeasurable432 Dext Dg w selected cur
    β outer ho hr hcur h p
  intro z hz
  exact actualOldRegisteredAnalyticRawPredictorReadEq432 S step c v
    (U z h) (Ubar z h) (V z h) (Qg z h) (Qext z h) R (pot h) p
    (hpot z h) (hRead z hz)

end
end Step17Source.Occupied.Marked
